# M157 · Buffer pool: page table and frames stay in sync: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the declaration **Rn_…** there.
Toggle its step or uncomment its probes and watch the same results appear. Generic annotations are
in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes with discriminators (`f.Holds?`), maps (`k in m`, `m[k]`,
`m[k := v]`, `m - {k}`), `ghost predicate`, lemmas with `requires`/`ensures`. **New here:** the
buffer pool (frames, page table, dirty and pinned pages), a data invariant you write yourself and
frozen lemmas with empty bodies that test it, guards inside a predicate, reading a failing lemma's
related locations to find the missing conjunct, and a view read through a map.

**The buffer pool.** A database reads disk pages into a few memory **frames** and works on the
copies there. The **page table** `pt` maps a PageId to the frame that holds it, so a lookup is one
map access; each frame also records which page it holds (`pid`). The two are redundant indexes of
one relation, and they must agree **both ways**. A frame is **dirty** when its copy was changed and
not yet written back; a **pin** is a user working on the page, and a pinned page may not be
evicted. Evicting a frame writes it back only if it is dirty, so a clean frame must already equal
the disk. PostgreSQL's buffer manager has the same parts: a buffer mapping table from page tag to
buffer id (`BufTableLookup`), a tag in every buffer descriptor, a reference count (the pins) and a
`BM_DIRTY` flag. A lookup that hits a resident page pins it again (`PinBuffer`, the exercise's
`Pin`); eviction picks an unpinned buffer, writes it out only if `BM_DIRTY` is set, and deletes
the old tag from the mapping table. The **view** `View(p)` is what a reader of page `q` sees: the
copy in the frame `pt` names, else the disk.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), or `✗` and what fails |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M157` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the lemma's `ensures` does not follow from its `requires` and what the verifier unfolds | here: strengthen `Inv`, the lemma body is frozen |
| Related location: this proposition could not be proved (inside `Inv`, or inside `WF`) | the part of a predicate that fails: the conjunct of `Inv` a step breaks, or the part of `WF` that `Inv` does not give | add a supporting conjunct (R2), or the missing one |
| element might not be in domain | a lookup `m[k]` (here `p.pt[…]` or `p.disk[…]`) where `k in m` is not known | put `k in m &&` before it, in the same conjunct (R1) |
| destructor 'pid' can only be applied to datatype values constructed by 'Holds' | a field read `p.frames[i].pid` where `p.frames[i].Holds?` is not known | guard it: `p.frames[i].Holds? ==> …` (R1) |
| assertion might not hold | the asserted fact is not known there (guide probes) | the step that would supply it |

---

## Part 1 · `Inv`

Statement: write the body of `ghost predicate Inv(p: Pool)`. The seven frozen lemmas after it are
its tests, and their bodies are empty, so each must follow from `Inv`'s body by itself: `InvWF`
(`Inv` gives `WF`), `InitInv` (an empty pool satisfies `Inv`), and for each step `Load`, `Pin`,
`Write`, `Unpin` and `Evict` under its precondition: `Inv` is kept, and `View` is unchanged (for
`Write`: changed at page `q` only). `Inv := true` fails `InvWF`; `Inv := false` fails `InitInv`. There is no proof code
to write: when a lemma fails, its error says which property `Inv` lacks.

### Writing a conjunct

**R1 · a guard `k in m &&` before a lookup `m[k]`** changes the **goal**. A predicate body is
checked once, for every value of its variables, and `m[k]` adds the goal `k in m`. Inside a
`forall`, what stands left of `==>` and of each `&&` is known while the rest is checked, so the
guard comes first; so does the discriminator (`s[i].Taken?`) before a field read (`s[i].badge`).
In the exercise the backward direction of the page table, "a frame that holds a page is the frame
`pt` names for it", reads `p.pt` at the frame's `pid`, so it needs both guards; so does the clean
conjunct's `p.disk[…]`. Placeholders: a locker room, `lockers: seq<Locker>` with
`Locker = Empty | Taken(badge: nat, bag: int)`, and `book: map<nat, nat>` from badge to locker.

| Experiment | Verifier |
|---|---|
| probe `ghost predicate R1_no_key(r: Room) { forall i :: 0 <= i < \|r.lockers\| && r.lockers[i].Taken? ==> r.book[r.lockers[i].badge] == i }` | ✗ "element might not be in domain" |
| probe `ghost predicate R1_key_last(r: Room) { forall i :: 0 <= i < \|r.lockers\| && r.lockers[i].Taken? ==> r.book[r.lockers[i].badge] == i && r.lockers[i].badge in r.book }` | ✗ "element might not be in domain" (the guard comes too late) |
| probe `ghost predicate R1_no_taken(r: Room) { forall i :: 0 <= i < \|r.lockers\| ==> r.lockers[i].badge in r.book && r.book[r.lockers[i].badge] == i }` | ✗ "destructor 'badge' can only be applied to datatype values constructed by 'Taken'" |

### Finding the missing conjunct

**R2 · an invariant lemma with an empty body** (`requires Ok(c) ensures Ok(Step(c))`) changes the
**goal list**. The verifier unfolds `Ok` and `Step` by itself; when the lemma fails, the error
carries two related locations: the `ensures`, and "this proposition could not be proved" at the
**conjunct of `Ok` that the step breaks**. A conjunct can be true of every reachable state and
still not be kept by a step, because some unreachable state satisfies `Ok` and steps out of it (a
counterexample to induction). The fix is a supporting conjunct that rules that state out. In the
guide, "every Taken locker belongs to a member" breaks under `Quit` when a second locker holds the
same badge; "no badge is in two lockers" fixes it. In the exercise: without the backward page-table
conjunct, two frames can hold the same page, one dirty and one clean. Evicting the dirty one writes
it back and changes the disk under the clean one, so `EvictOk` fails on `Inv(Evict(p, i))` with its
related location at the clean conjunct. Placeholders: `Club(lockers, members: set<nat>)`;
`Quit(c, i)` frees locker `i` and removes its badge from `members`.

| Experiment | Verifier |
|---|---|
| off R2 `&& NoTwice(c.lockers)` | ✗ postcondition `ensures R2_Ok(Quit(c, i))` |

### The view through the page table

**R3 · a view through a map, `map k | k in d :: if k in m then m[k] else d[k]`,** changes the
**context**. `d` is the backing store (the disk) and `m` holds copies that win over it (the frames,
reached through `pt`). Two such maps are compared key by key with no step, so a frozen "the view is
unchanged" lemma needs no body when every key's value agrees. Dropping the copy of key `k` keeps
the view only when the copy equals `d[k]`; writing it back first (`d[k := m[k]]`) always does.
That is `Evict`: the dirty branch writes back, the clean branch relies on "a clean frame equals the
disk", which only `Inv` can say. Updating a view at `k` keeps its keys only when `k` was a key:
`View(Write(p, q, v)) == View(p)[q := v]` needs `q` on disk, which `WF` gives for every key of `pt`.
Placeholders: `d, m: map<nat, int>`, `k: nat`, `v: int`, `w` the view, `d2 = d[k := m[k]]`.

| Experiment | Verifier |
|---|---|
| probe `assert w.Keys == d.Keys;` | ✓ known |
| probe `assert k in m && k in d && m[k] == d[k] ==> w == (map x \| x in d :: if x in m - {k} then m[x] else d[x]);` | ✓ known |
| probe `assert k in m && k in d ==> w == (map x \| x in d :: if x in m - {k} then m[x] else d[x]);` | ✗ unknown |
| probe `assert k in m && k in d ==> w == (map x \| x in d2 :: if x in m - {k} then m[x] else d2[x]);` | ✓ known |
| probe `assert k in d ==> w[k := v].Keys == d.Keys;` | ✓ known |
| probe `assert w[k := v].Keys == d.Keys;` | ✗ unknown |

### Worked combination

**W1 · R1 + R2 + R3:** a member moves from locker `i` to the empty locker `j`, and the desk
rewrites the book at the badge found **in locker `i`**. The view `Bags` (which bag each booked
badge has, read through the book) must not change. That needs the book read both ways: forward
(`BookOk`, like the exercise's `WF`) and backward (`W1_Back`, R1's shape). Without the backward
conjunct a second locker can hold the same badge with a different bag, and be the one the view
showed; without the forward one a booked badge can name the empty locker `j`. The same two-way
agreement is what `Evict` needs, since it deletes `pt[pid]` for the `pid` stored in the frame.

| Experiment | Verifier |
|---|---|
| off W1 `&& BookOk(r)` | ✗ postcondition `ensures Bags(Move(r, i, j)) == Bags(r)` |
| off W1 `&& W1_Back(r)` | ✗ postcondition `ensures Bags(Move(r, i, j)) == Bags(r)` |

## Traps

- **`WF` is only one direction.** It says what `pt` names holds that page; it says nothing about a
  frame that `pt` does not name. `WF` alone is kept by every step, and every lemma verifies except
  `EvictOk`'s view `ensures`: `Evict` deletes `pt[pid]` for the `pid` in the frame, which may not
  be the frame `pt` named.
- **A clean frame is a promise about the disk.** `Evict` writes nothing back for a clean frame, so
  `View` switches from the frame's copy to `disk[pid]`. Only `Inv` can say they are equal.
- **The view error has no related location inside `Inv`.** A failing `View(…) == View(p)` points
  only at the `ensures`: ask which state the step would get wrong, then add the conjunct that rules
  it out. A failing `Inv(Step(…))` does point at the conjunct that breaks (R2).
- **Guards come first.** `p.pt[x]` needs `x in p.pt`, `p.disk[x]` needs `x in p.disk` (or a
  conjunct before it that gives it), and `p.frames[i].pid` needs `p.frames[i].Holds?`, to the left
  in the same conjunct (R1).
- **`true` and `false` are rejected.** `Inv := true` fails `InvWF`; `Inv := false` fails
  `InitInv`; an `Inv` that bounds the pins fails a step that moves them: `pins == 0` fails `LoadOk` and
  `PinOk`, `pins > 0` fails `UnpinOk`, `pins <= 1` fails `PinOk`.
  Every `Inv` that passes holds of every pool the steps reach.
- **Several errors: fix the first.** A failing `ensures` is assumed afterwards, and an unguarded
  lookup also shows up as postcondition errors in other lemmas. `./check` shows only the
  last errors in full; run `./check -v dafny M157` or read the editor's Problems panel to see them
  all.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a conjunct you can switch off | one per line, `&& …` | R2 |
| read a map at a value found elsewhere | `x in m && m[x] == …` (guard first) | R1 |
| read a field of one constructor | `s[i].Holds? ==> … s[i].pid …` | R1 |
| "every frame that holds a page …" | `forall i :: 0 <= i < \|p.frames\| && p.frames[i].Holds? ==> …` | R1 |
| a lemma fails on `Inv(Step(…))` | read the related location: that conjunct is broken; add what rules out the bad state | R2 |
| a lemma fails on a `View` ensures | find the state where the step changes what a reader sees; rule it out in `Inv` | R3, W1 |
| drop a cached copy without changing the view | the copy equals the backing value, or write it back first | R3 |
| two redundant indexes of one relation | state both directions: map → seq and seq → map | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
