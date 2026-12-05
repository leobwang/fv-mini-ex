# H087 · B+-tree insert with leaf split (height 2, fan-out 3): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`/`proof fn`/`spec fn`, `requires`/`ensures`, `while` loops with
invariants and `decreases`, `u64`/`usize`, tuples, `Vec` and its view `v@`, `forall`/`exists`,
`assert forall … implies … by { }`, `&mut` parameters with `old(v)`/`final(v)`, sequence
extensionality `=~=` (M037 R6). From M161: `Tree2`, `in_child`, `wf`, and the routing and scan loops.
**New here:** a `Map` view built by recursion, induction lemmas on a `drop_last`-recursive spec fn,
lining up a changed sequence with the recursion, when `insert` and `union_prefer_right` commute,
changing an inner `Vec` in place (`set`, `insert`, `split_off`), `Vec::insert` on the outer `Vec`,
ghost snapshots and `Ghost` parameters, and supplying the pair of terms a two-term trigger needs.

**The tree and its view (frozen in the exercise).** A B+-tree keeps its (key, value) pairs only in
its leaves; the root holds **separator** keys that route a key to one leaf. `Tree2` is M161's root
over 1 to 3 leaves (**fan-out** 3): `seps` holds the separators and `leaves[i]` is leaf `i`, a `Vec` of
`(key, value)` pairs, at most 3 per leaf. `in_child(seps, i, k)` says leaf `i` covers key `k`:
`seps[i - 1] <= k` (skipped for `i == 0`) and `k < seps[i]` (skipped for the last leaf). A key equal to
a separator belongs to the leaf on its right (E117's convention). `wf(t)`: `seps.len() ==
leaves.len() - 1`, the separators strictly increase, each leaf's keys strictly increase, and every
key of leaf `i` is covered by leaf `i`.

The content is a vstd `Map<u64, u64>`, a finite map. `m.contains_key(k)` says `k` is a key,
`m.insert(k, v)` maps `k` to `v` (added or overwritten), and `m1.union_prefer_right(m2)` has the keys
of both, with `m2`'s value where both have one. `leaf_map(l)` inserts the pairs of `l` in order
(it peels off the last pair: `leaf_map(l.drop_last()).insert(l.last().0, l.last().1)`), and
`tree_map(ls)` is the union of the leaf maps from left to right (it peels off the last leaf).
`view(t) = tree_map(t.leaves@)`.

**Leaf split.** When the leaf that covers `k` would get a 4th entry, it splits into two leaves side
by side, and the right one's first key becomes a separator between them. The usual split, used
below, is 2+2: the leaf keeps its first two entries and a new leaf with the last two goes right
after it. The spec checks only `wf` and the view, so any well-formed split (3+1 too) is accepted.
`wf` sets no minimum fill (a leaf may even be empty); a real B+-tree keeps each leaf at least half
full.

```
 before (leaf c full, k new):   seps: …  s_{c-1} |              | s_c …
                                leaf c: [a, b, d]  + k  ->  [a, b, k, d] (sorted, 4 entries)
 after:                         seps: …  s_{c-1} |   k   | s_c …
                                leaf c: [a, b]     leaf c+1: [k, d]
```

With 3 leaves already there is no room for a 4th (the root itself would have to split), so `insert`
returns `false` and changes nothing.

**Given in the exercise** (outside the spec, already proved): `route` and `find`, M161's separator
loop and leaf scan as helper fns, and `lemma_wf_update`, which says that replacing leaf `c` by a
sorted leaf of at most 3 entries, all covered by leaf `c`, keeps `wf`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H087` checks that.
To try a checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on a lemma's map equality (`leaf_map(…) == …`, `tree_map(…) == …`) | the induction did not go through: no recursive call, or the call speaks about a sequence the verifier does not see is the same one | the recursive call (R1) after an `=~=` that lines up `drop_last` (R2) |
| postcondition not satisfied, on `tree_map(ls.update(c, nl)) == tree_map(ls).insert(k, v)` in the step | a later leaf could also have `k` | the absence fact for the last leaf (R3) |
| precondition not satisfied, at a lemma call | a `requires` of the lemma is not known at the call; the ✘ line names it | the fact before the call: often an `=~=` (W2), or the call placed before the write it is about (R6) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| Resource limit (rlimit) exceeded, on `fn insert` | the solver gave up, usually because a fact it needed is missing and it searched too long; it often comes with a real error | fix the real error first; if it stays alone, move a part of the proof into a lemma or helper fn with a small `requires` (in the exercise: call `lemma_wf_update` when no split happens) |
| note: recommendation not met (at `old(t).leaves[c as int]` in a `requires`) | not an error by itself: a spec index not known to be in range | it goes away with the real error's fix |
| note: … datatype is opaque here (in a ✔/✘ tree) | information: `Vec` is a type whose contents the solver sees only through its view `v@` | nothing |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `m.contains_key(k)`
as `m.dom().to_iset().contains(k)`, `a + b` on sequences as `a.add(b)`, and some subterms as `tmp%`.
For a `&mut` parameter `t`, `mut_ref_current(old(t))` is `old(t)` and `mut_ref_future(old(t))` is `final(t)`.

---

## Part 1 · `insert`

Statement: given `wf(old(t))`, either insert succeeds (`ok`): the tree is well formed and
`view(final(t)) == view(old(t)).insert(k, v)`; or it refuses (`!ok`): `*final(t) == *old(t)`, `k` is
not a key of the old view, there are 3 leaves, and the leaf that covers `k` holds 3 entries. So a
refusal is allowed only when a split is needed and no 4th leaf fits.

### Induction on a `drop_last`-recursive spec fn

**R1 · a recursive call on `s.drop_last()` in a `proof fn` with `decreases s.len()`** changes the
**context**: the call's `ensures` for the shorter sequence become known. That is the induction
hypothesis. The recursive spec fn in the goal unfolds one level by itself (its call appears in the
goal), so the step from the shorter sequence to `s` often needs nothing else. `decreases s.len()`
makes Verus check that the call is on a shorter sequence. Put the call under `if s.len() > 0`: the
empty case is the base case. Placeholders: the log `s: Seq<(u32, u32)>`, a bound `n`, a sensor `x`.

| Experiment | Verifier |
|---|---|
| off R1 `r1_ids_below(s.drop_last(), n, x);` | ✗ postcondition `readings(s).contains_key(x) ==> x < n` |
| probe `assert(readings(s.drop_last()).contains_key(x) ==> x < n);` | ✗ unknown |

The probe sits before the call: the hypothesis is not known until the call is made.

**R2 · `assert(s2.drop_last() =~= s.drop_last().update(p, e));`** changes the **context**. When the
lemma is about a changed sequence `s2` (here `s.update(p, e)`; in the exercise also `l.insert(p, e)`,
`ls.update(c, a).insert(c + 1, b)`, `a + b`), the spec fn on `s2` unfolds to `s2.drop_last()`, while the
recursive call speaks about `s.drop_last()` changed the same way. The two are the same sequence, but
the verifier sees that only after `=~=` compares them element by element. In the base case (the
change sits at the last position) the change falls off: `s2.drop_last() =~= s.drop_last()`.
Placeholders: `s`, an index `p`, a new reading `w`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(s2.drop_last() =~= s.drop_last());` | ✗ postcondition `readings(s.update(p, (s[p].0, w))).dom() == readings(s).dom()` |
| off R2 `assert(s2.drop_last() =~= s.drop_last().update(p, (s[p].0, w)));` | ✗ postcondition `readings(s.update(p, (s[p].0, w))).dom() == readings(s).dom()` |

For `l.insert(p, e)` the base case is `p == l.len()` (`l2.drop_last() =~= l`), and the step's form is
`l.drop_last().insert(p, e)`. For `a + b`, induct on `b`: `(a + b).drop_last() =~= a + b.drop_last()`.

### When two map updates commute

**R3 · a fact `!n.contains_key(x)`** changes the **goal**
`m.insert(x, w).union_prefer_right(n) == m.union_prefer_right(n).insert(x, w)`: with it the goal is
provable. An equality of maps written in an `ensures` (or `assert`) is proved key by key. At the key
`x` the left side takes `n`'s value if `n` has one, and the right side takes `w`. In the exercise
this is the step of `lemma_tree_update`: the last leaf's map lands on top of a map that already
sends `k` to `v`. Get the fact from an absence lemma (`lemma_leaf_absent`, an R1 induction:
no pair of `l` has key `x` implies `!leaf_map(l).contains_key(x)`). Placeholders: maps `m n:
Map<u32, u32>`, a key `x`, a value `w`.

| Experiment | Verifier |
|---|---|
| off R3 `!n.contains_key(x),` | ✗ postcondition `m.insert(x, w).union_prefer_right(n) == m.union_prefer_right(n).insert(x, w)` |
| probe `assert(m.insert(x, w).union_prefer_right(n)[x] == w);` | ✓ known |

### Changing the tree in place

**R4 · `st.logs[i].insert(0, (x, w));`** (also `.set(p, e)`, `.split_off(n)`, `.push(e)`) changes the
**context**: it changes the inner `Vec` `logs[i]` in place. Afterwards `logs[i]@` is the old one with
the change, every other `logs[j]` is unchanged, and `logs.len()` is unchanged. The same works through
a `&mut` parameter: `t.leaves[c].insert(p, (k, v))` on `t: &mut Tree2`. In spec code the index needs
`as int`: `st.logs[i as int]`. Placeholders: `st: &mut Station` with `logs: Vec<Vec<(u32, u32)>>`.

| Experiment | Verifier |
|---|---|
| off R4 `st.logs[i].insert(0, (x, w));` | ✗ postcondition `final(st).logs[i as int]@ == old(st).logs[i as int]@.insert(0, (x, w))` |
| probe `assert(st.logs[i as int][0] == (x, w));` | ✓ known |

`Vec::insert(i, x)` on the outer `Vec` (`t.leaves.insert(c + 1, right)`) works the same way: entries
from `i` on move up by one. At this Verus it has no requires beyond `i <= len`.

**R5 · `let back = v.split_off(3);`** changes the **context**: `v` keeps its first 3 entries,
`v@ == old v@.subrange(0, 3)`, and `back@ == old v@.subrange(3, len)`. It works in place on an inner
`Vec` too (`t.leaves[c].split_off(2)`). `slice::to_vec` is not supported, so `split_off` (or a push
loop) is the way to cut a `Vec`. Placeholders: `v: &mut Vec<u32>` of length 5, a snapshot `v0 = v@`.

| Experiment | Verifier |
|---|---|
| off R5 `let back = v.split_off(3);` | ✗ postcondition `final(v)@ == old(v)@.subrange(0, 3)` |
| probe `assert(back@ == v0.subrange(3, 5));` | ✓ known |

### Ghost state

**R6 · `let ghost v0 = v@;` and a `Ghost(orig): Ghost<Seq<u32>>` parameter** change the **context**
of a helper. A ghost snapshot names a state you are about to change, so that later proof lines, a
lemma call, or a helper's `requires` can still speak about it. The helper takes it as a `Ghost`
parameter: its `requires`/`ensures` may mention `orig`, its code never reads it. The caller passes
`Ghost(v0)`. In the exercise: `let ghost ot = *t;` before writing leaf `c`, then `lemma_tree_update`
on `ot.leaves@`, and `split_leaf(t, c, Ghost(ot))`. A lemma about the old leaf is called BEFORE the
write, while `t.leaves[c as int]@` still is the old leaf; afterwards it is the new one. Placeholders:
`v: &mut Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R6 `old(v)@ == orig.push(9),` | ✗ postcondition `final(v)@ == orig` |
| probe `r6_undo(v, Ghost(v@));` | ✗ precondition `old(v)@ == orig.push(9)` |

The probe passes the current state instead of the snapshot: `v@` already ends in 9, so it is not
`orig.push(9)` for `orig == v@`.

### Separator bounds

**R7 · `assert(s[0] < s[2]);`** changes the **context**: it applies `rising` at the pair `(0, 2)`.
`rising`'s `forall` (like the milestones' `sorted`) has the two terms `s[a]`, `s[b]` as its trigger,
and fires only when both are already in the proof. When the bound on the smaller element is itself
a `forall` (`forall|j| lo <= s[j]`), no line mentions `s[0]` until the assert does. In the exercise:
the new separator `nl[2].0` must exceed `seps[c - 1]`, which bounds `nl[0].0`;
`assert(nl[0].0 < nl[2].0);` is the whole proof of `lemma_wf_split`. Placeholders:
`s: Seq<u32>` of length 4, a bound `lo`.

| Experiment | Verifier |
|---|---|
| off R7 `assert(s[0] < s[2]);` | ✗ postcondition `lo < s[2]` |

### Worked combinations

**W1 · R1 + R2 on the outer sequence:** replacing site `i`'s log by a log `w` with the same readings
keeps `merged`. Induction on `sites` with base case `i == sites.len() - 1`, where the update falls
off with `drop_last`; in the step, line up `drop_last` with the recursive call. The exercise's
`lemma_tree_update` adds R3 to this step; `lemma_tree_split` has the same step and a base case that
drops two leaves.

| Experiment | Verifier |
|---|---|
| off W1 `assert(s2.drop_last() =~= sites.drop_last());` | ✗ postcondition `merged(sites.update(i, w)) == merged(sites)` |
| off W1 `assert(s2.drop_last() =~= sites.drop_last().update(i, w));` | ✗ postcondition `merged(sites.update(i, w)) == merged(sites)` |
| off W1 `w1_same_readings(sites.drop_last(), i, w);` | ✗ postcondition `merged(sites.update(i, w)) == merged(sites)` |

**W2 · R4 + R5 + R6:** cut site `i`'s 4-pair log into two sites of two pairs each. A snapshot names
the log before the cut; `split_off(2)` cuts it in place; `Vec::insert(i + 1, back)` puts the back half
right after it. The concatenation in the `ensures` closes by itself (an `==` on sequences written in
an `ensures` is proved element by element). Passing the same fact to a lemma's `requires` is
different: there it needs `assert(… =~= …)` first, as `split_leaf` does before `lemma_tree_split`.

| Experiment | Verifier |
|---|---|
| off W2 `st.logs.insert(i + 1, back);` | ✗ postcondition `final(st).logs.len() == old(st).logs.len() + 1` · ✗ postcondition `final(st).logs[i as int]@ + final(st).logs[i + 1]@ == old(st).logs[i as int]@` |
| probe `assert(st.logs[i as int]@ + st.logs[i + 1]@ == before);` | ✓ known |

The exercise puts these together bottom-up: the leaf lemmas are R1 + R2, the tree lemmas W1 (+ R3),
`lemma_wf_split` is R7, `split_leaf` is W2 plus two lemma calls, and `insert` calls the given
`route` and `find`, takes a snapshot (R6), makes one in-place write (R4), and calls the lemmas.

## Traps

- **Call a lemma about the old leaf BEFORE writing it** (R6). After `t.leaves[c].insert(p, (k, v))`,
  `t.leaves[c as int]@` is the new leaf; `lemma_leaf_upsert` needs the old one, so call it first, or
  on a snapshot.
- **`tree_map` unfolds one level only.** In `lemma_tree_split`'s base case the new sequence has two
  more levels to peel; the second unfolds only when a line mentions it: assert
  `tree_map(ls2.drop_last()) == tree_map(ls.drop_last()).union_prefer_right(leaf_map(a@))`.
- **`=~=` before a lemma's `requires`, not before an `ensures`** (W2). A sequence `==` written in an
  `ensures` or `assert` is compared element by element; one needed as a lemma's precondition
  (`ls[c]@ == a@ + b@`) is not, so assert it with `=~=` just before the call.
- **`final(t) == old(t)` is rejected** before verification ("The result of `final` must be
  dereferenced"): the spec says `*final(t) == *old(t)`.
- **Spec indexes are `int`.** `t.leaves[c as int]` needs the cast (`c` is `usize`); `c + 1` in spec
  code is already an `int`, and a lemma's `int` parameter takes `c as int`.
- **Resource limit on a long `insert`.** Keep `insert` short: routing and scanning in the given
  helper fns, the split in `split_leaf`, and `wf` of the unsplit tree in the given
  `lemma_wf_update`. Without that call the reference `insert` still verifies, but it needs several
  times the solver resources, and an unrelated change elsewhere in the file (a correct 3+1
  `split_leaf`) is enough to make it fail with "Resource limit (rlimit) exceeded". If that error
  stays after every real error is fixed, move a piece of the proof into a lemma with a small
  `requires`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a `drop_last`-recursive spec fn | `decreases s.len()` and `if s.len() > 0 { lemma(s.drop_last(), …); }` | R1 |
| line up a changed sequence with the recursion | `assert(s.update(p, e).drop_last() =~= s.drop_last().update(p, e));` (base: `=~= s.drop_last()`) | R2 |
| the same for insert / concat | `assert(l.insert(p, e).drop_last() =~= l.drop_last().insert(p, e));` · `assert((a + b).drop_last() =~= a + b.drop_last());` | R2 |
| move `insert(x, w)` past a union with `n` | know `!n.contains_key(x)` (an absence lemma by R1) | R3 |
| write into an inner `Vec` in place | `t.leaves[c].set(p, (k, v));` · `t.leaves[c].insert(p, (k, v));` (spec: `t.leaves[c as int]`) | R4 |
| insert into the outer `Vec` | `t.leaves.insert(c + 1, right);` · `t.seps.insert(c, sep);` | R4 |
| cut a `Vec` after 2 entries | `let right = t.leaves[c].split_off(2);` (left keeps `subrange(0, 2)`) | R5 |
| name the state before a change | `let ghost ot = *t;` then `lemma(ot.leaves@, …)` | R6 |
| hand an old state to a helper fn | parameter `Ghost(o): Ghost<Tree2>`, call `split_leaf(t, c, Ghost(ot));` | R6 |
| keep a big fact out of a long fn | a lemma with a small `requires`: `lemma_wf_update(ot, c as int, t.leaves[c as int], *t);` | |
| apply a two-term trigger at a pair | `assert(nl[0].0 < nl[2].0);` | R7 |
| a sequence equality as a lemma's precondition | `assert(mid.leaves[c as int]@ =~= t.leaves[c as int]@ + right@);` before the call | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
