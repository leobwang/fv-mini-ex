# H149 · Soft-updates rename: crashes only leak: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, datatypes,
maps (`m[k := v]`, `m - {k}`, `k in m`), sets, sequences, slices and `+`, and an induction on a
sequence by a recursive lemma call under `{:induction false}` (E139, M262). **New here:**
designing the write order of a crash-safe operation; `opaque` and `reveal`; the size of a set
comprehension through a set equation; a member that makes a set nonempty; the snoc step that
turns a front-peeling `Apply` into a crash cut at the end; `forall` statements that prove a
quantified clause one element at a time; and splitting the crash points into phases.

**The model.** This topic's crash model, with a block datatype. A disk `d: Disk` is a `seq<Blk>`
of 4 blocks (`Shape(d)`):

| Block | Constant | Contents |
|---|---|---|
| 0 | `SRC` | `DirB(entries)`: the source directory, a map from names (`Name`, a string) to inode numbers (`Ino`, a nat) |
| 1 | `DST` | `DirB(entries)`: the destination directory, a different one |
| 2 | `ITAB` | `ITab(inodes)`: the inode table; each allocated inode maps to `Meta(nlink, blocks)`, its link count and the set of data blocks it owns |
| 3 | `BMAP` | `BMap(used)`: the block bitmap, the set of blocks marked used |

All inodes are regular files (no directory names another directory). `Names(m, i)` is the set of
names that map to `i` in `m`, and `Count(d, i) = |Names(src, i)| + |Names(dst, i)|` the number of
entries naming `i`. A write `Write(addr, val)` overwrites block `addr`; `Apply(d, ws)` performs
the writes front to back; each write is atomic and they reach the disk in program order, so a
crash after `k` writes leaves `Crash(d, ws, k) = Apply(d, ws[..k])`.

**Leak versus dangle.** A crash state is acceptable when it is `LeakOnly`: every entry names an
allocated inode, and every allocated inode has `nlink >= Count` and its blocks marked used. Two
things may go wrong without harm: an `nlink` that is too high (the inode outlives its last name,
a leak), and a used block nobody owns (a leaked block). A background scan reclaims both later,
and the file system mounts without fsck. The harmful states are the dangling ones: an entry
naming a freed inode, an `nlink` below `Count` (one unlink would free a file that still has a
name), a file owning a block marked free (the allocator would hand it out twice).
`Consistent(d)` is the clean state: `LeakOnly`, every `nlink` equal to its `Count`, and no block
with two owners.

**What a crash must preserve.** `LeakOnly` looks at the crash state alone. It accepts a file whose
blocks were dropped, two files that own the same block, and an unrelated name that vanished.
`Preserved(d, c, a, b)` compares the crash state `c` with the disk `d` before the rename:

- every inode in `c` is an inode of `d` with the same `blocks` (its `nlink` may differ). `d` is
  `Consistent`, so no block has two owners in `c` either;
- `src` is the old `src`, or the old one without `a`;
- `dst` is the old `dst`, or the old one with `b` naming `f`;
- `a` is still in `src`, or `b` already names `f`.

The rename is still not atomic: a crash can leave both names, and spare links are allowed.

**The rename.** `PosixRename(d, a, b)` is `rename("src/a", "dst/b")` done at once: `b` in `dst`
names `f`, the inode `a` named, and `a` leaves `src`. If `b` named a file `g` before, `g` loses a
link; if that was its last, `g` leaves the inode table and its blocks leave the bitmap. You pick
the order of the single-block writes (McKusick and Ganger's soft-updates rules):

| Rule | Write this | before this | A crash between them would leave |
|---|---|---|---|
| a new entry needs a spare link | `f`'s nlink + 1 | the entry `b := f` | two entries for `f`, nlink one short |
| keep a name until the new one is on disk | the entry `b := f` | removing `a` | `f` named by nothing (lost) |
| unlink before you free | the entry `b := f` (overwrites `g`'s entry) | lowering or freeing `g` | an entry naming a freed `g` |
| free the inode before its blocks | removing `g` from the table | clearing `g`'s blocks | `g` owning blocks marked free |

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H149` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and for a predicate the clause inside it) | on that path the known facts do not give that `ensures` | the missing set equation, lemma call or `forall` statement on that path |
| assertion might not hold | the asserted fact is not known there; for a set equation about `Names`, often a missing `reveal Names();` | the step that supplies it (R4) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary element | the lemma call(s) at that element in the body (R7) |
| cannot prove termination; try supplying a decreases clause | a recursive call passes a new value (a disk, a volume) as its first argument, so the default measure fails | `decreases` on the sequence that shrinks (R1) |
| a precondition for this call could not be proved | a lemma is called where its `requires` is not known: `Early` with `k` above 3, `CrashStep` past the end of the plan | call the lemma that fits, or fix the plan |
| destructor 'inodes' can only be applied to datatype values constructed by 'ITab' (with function precondition errors at `Count`) | the verifier does not know what `Crash(d, p, k)` is, so not even its shape | the `CrashStep` calls that compute it |

---

## Part 1 · `RenamePlan`

Statement: a compiled function giving the writes of the rename as a sequence of `Write` values,
in an order you choose. Its `ensures InBounds(…)` holds by itself for writes to blocks 0 to 3.
The order is checked by `RenameCrashSafe` (every prefix must be `LeakOnly` and `Preserved`), the end
state by `RenameDone`. Five writes do it, in the order of the rule table above. For the last two,
the inode table and the bitmap of `PosixRename(d, a, b)` itself are the right values: then the end
state is `PosixRename(d, a, b)` block by block.

There is no guide entry for this part: it is a design decision, and SKELETON · RenamePlan lists
what each wrong order does to the proofs.

## Part 2 · `RenameDone`

Statement: after the whole plan, the disk is `PosixRename(d, a, b)`. `Apply` peels the plan from
the front, while every crash point (and every proof about the plan) cuts it at the end. Two
milestones bridge the two: `ApplySnoc` (one more write at the end) and `CrashStep` (the disk after
`k + 1` writes).

### An induction whose first argument changes

**R1 · `decreases ts` on a lemma** changes the **goal list**. The recursive call gets a
termination goal. With no `decreases`, Dafny compares the parameters in order, first one first;
the call passes a new value as the first argument (the volume `v + ts[0]` here, the disk after one
write in `ApplySnoc`), which is not smaller, so the goal fails. `decreases ts` compares only the
sequence, and `ts[1..]` is a part of it. In the exercise the clause goes on its own line under
`ApplySnoc`'s `ensures`. Placeholders: `Vol(v, ts)`, the volume of a speaker that starts at `v`
and gets the knob turns `ts`, front to back (front-peeling, like `Apply`).

| Experiment | Verifier |
|---|---|
| off R1 `decreases ts` | ✗ termination `R1_decreases(v + ts[0], ts[1..]);` |

### The tail of an append

**R2 · `assert (ts + [t])[1..] == ts[1..] + [t];`** changes the **context**. `Vol(v, ts + [t])`
unfolds by itself into the first turn and `Vol` of `(ts + [t])[1..]`, while an induction
hypothesis talks about `ts[1..] + [t]`: the same elements, different text. The verifier compares
two sequences element by element only when an assert asks it to. Placeholders: `Vol`, `ts`
nonempty, one more turn `t`.

| Experiment | Verifier |
|---|---|
| off R2 `assert (ts + [t])[1..] == ts[1..] + [t];` | ✗ postcondition `ensures Vol(v, ts + [t]) == Vol(v + ts[0], ts[1..] + [t])` |

`ApplySnoc` is R2 plus the recursive call on the disk after `ws[0]` and `ws[1..]`, with R1 for
termination. Its empty case needs no step: the verifier sees that `ws + [w]` is `[w]` when
`|ws| == 0`.

### A crash cut as one more write at the end

**R3 · `assert ts[..k + 1] == ts[..k] + [ts[k]];`** changes the **context**: the first `k + 1`
elements are the first `k` followed by element `k`. After it, a fact about `s + [x]` (here, in
the exercise `ApplySnoc`) applies to `ts[..k + 1]`. Placeholders: `Vol`, `k < |ts|`.

| Experiment | Verifier |
|---|---|
| off R3 `assert ts[..k + 1] == ts[..k] + [ts[k]];` | ✗ postcondition `ensures Vol(v, ts[..k + 1]) == Vol(v, ts[..k] + [ts[k]])` |

`CrashStep` is R3 followed by `ApplySnoc(d, ws[..k], ws[k])`. `RenameDone` then calls `CrashStep`
at `0, 1, 2, 3, 4` and needs one more R3-style assert, `p[..5] == p`: the last call talks about
`Apply(d, p[..5])`, the goal about `Apply(d, p)`.

## Part 3 · `RenameCrashSafe`

Statement: for every crash point `k`, the disk is `LeakOnly` and `Preserved`, `f` is still named by
some entry (`Count(…, f) >= 1`), and if `b` existed it still does. The milestones split the crash
points into the directory phase (`Early`, `k <= 3`) and the clean-up phase (`Late`, `k` = 4 or 5),
which keeps each proof small. In each phase the verifier computes the crash state from the
`CrashStep` calls; what it cannot do alone is count entries.

### Counting entries under an opaque function

**R4 · `reveal Copies();`** changes the **context**: from that line on, the body of the opaque
function is known, so `l in Copies(sh, bk)` unfolds to `l in sh && sh[l] == bk`. Before it, the
probe fails. `Names` in the exercise is opaque in the same way: outside a `reveal Names();` the
verifier knows only that it is some function of its arguments, so `Count` stays two opaque terms
and the big lemmas stay cheap. Reveal in the counting lemmas only. Placeholders: a shelf
`sh: map<string, int>` from slot labels to book numbers; `Copies(sh, bk)`, the labels whose slot
holds `bk`.

| Experiment | Verifier |
|---|---|
| probe `assert l in Copies(sh, sh[l]);` | ✗ unknown |
| off R4 `reveal Copies();` | ✗ postcondition `ensures l in Copies(sh, sh[l])` |

**R5 · `assert Copies(sh[l := bk], bk) == Copies(sh, bk) + {l};`** changes the **context**. The
size `|S|` of a set comprehension is never computed, and the size after a change is not known
either (the first probe). A set equation whose right side is a known set with one element added
or removed is proved member by member; then the size follows from the built-in facts
`|S + {x}| == |S| + 1` (for `x !in S`) and `|S - {x}| == |S| - 1` (for `x in S`). The second
probe shows the side fact is known. Placeholders: `Copies`, a label `l` not on the shelf, a book
`bk`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Copies(sh[l := bk], bk)\| == \|Copies(sh, bk)\| + 1;` | ✗ unknown |
| off R5 `assert Copies(sh[l := bk], bk) == Copies(sh, bk) + {l};` | ✗ postcondition `ensures \|Copies(sh[l := bk], bk)\| == \|Copies(sh, bk)\| + 1` |
| probe `assert l !in Copies(sh, bk);` | ✓ known |

`NamesPut` is R5 in three cases (the name stops naming `i`: minus `{n}`; starts: plus `{n}`;
neither: unchanged), and `NamesDel` (yours, `ensures |Names(m - {n}, i)| == |Names(m, i)| - (if
n in m && m[n] == i then 1 else 0)`) in two.

**R6 · `assert l in Copies(sh, 7);`** changes the **context**: a set with a member you have named
has size at least 1. The verifier never looks for a member by itself. Placeholders: `Copies`, a
label `l` whose slot holds book 7.

| Experiment | Verifier |
|---|---|
| off R6 `assert l in Copies(sh, 7);` | ✗ postcondition `ensures \|Copies(sh, 7)\| >= 1` |

`Named` is R6 for a name `n` in `m` and the inode `m[n]`. A size is a `nat`, which gives R6's
fact from the other side too: if `NamesDel` says `|Names(src - {a}, f)| == |Names(src, f)| - 1`,
then `|Names(src, f)| >= 1` follows with no step.

### A clause for every inode

**R7 · a `forall` statement, `forall l: string | l in sh ensures Q(l) { L(l); }`,** changes the
**context**: it proves `Q(l)` for an arbitrary `l` with the body's help, and afterwards
`forall l :: l in sh ==> Q(l)` is known. A lemma call alone talks about one value; `LeakOnly`'s
clauses are about every inode and every name, so each needs this form. Placeholders: `Copies`,
the R4 lemma as the per-label call.

| Experiment | Verifier |
|---|---|
| off R7 `R4_reveal(sh, l);` | ✗ forall postcondition `forall l: string \| l in sh ensures \|Copies(sh, sh[l])\| >= 1 {` |

In `Early` and `Late`: `forall i: Ino | i in c[ITAB].inodes ensures c[ITAB].inodes[i].nlink >= Count(c, i)`,
whose body calls `NamesPut(dst, b, f, i)` and `NamesDel(src, a, i)`. The crash state's
directories are `src` or `src - {a}` and `dst` or `dst[b := f]`; with both facts at `i` the
verifier uses whichever matches.

### Worked combinations

**W1 · R4 + R5:** move a book from slot `l1` to an empty slot `l2`. Two set equations, one per
change, and the count of that book comes out unchanged. A `reveal` that is missing makes both
equations fail as well as the goal.

| Experiment | Verifier |
|---|---|
| off W1 `reveal Copies();` | ✗ postcondition `ensures \|Copies((sh - {l1})[l2 := sh[l1]], sh[l1])\| == \|Copies(sh, sh[l1])\|` · ✗ assertion `assert Copies(sh - {l1}, bk) == Copies(sh, bk) - {l1};` · ✗ assertion `assert Copies((sh - {l1})[l2 := bk], bk) == Copies(sh - {l1}, bk) + {l2};` |
| off W1 `assert Copies(sh - {l1}, bk) == Copies(sh, bk) - {l1};` | ✗ postcondition `ensures \|Copies((sh - {l1})[l2 := sh[l1]], sh[l1])\| == \|Copies(sh, sh[l1])\|` |
| off W1 `assert Copies((sh - {l1})[l2 := bk], bk) == Copies(sh - {l1}, bk) + {l2};` | ✗ postcondition `ensures \|Copies((sh - {l1})[l2 := sh[l1]], sh[l1])\| == \|Copies(sh, sh[l1])\|` |

The exercise keeps the two changes in two lemmas (`NamesPut`, `NamesDel`) and calls both, since
a crash state may have either change, both, or neither.

**W2 · R4 + R6 + R7:** when no copy of a book is left, no slot holds it. A `forall` statement over
the slots; in its body, a slot that held the book would be a named member of an empty set. The
probe shows the body's goal before the step.

| Experiment | Verifier |
|---|---|
| off W2 `reveal Copies();` | ✗ assertion `assert sh[l] == bk ==> l in Copies(sh, bk);` |
| probe `assert sh[l] != bk;` | ✗ unknown |
| off W2 `assert sh[l] == bk ==> l in Copies(sh, bk);` | ✗ forall postcondition `forall l: string \| l in sh ensures sh[l] != bk {` |

This is `Late`'s freed-inode case: after the clean-up write `g` has left the inode table, so
`LeakOnly`'s entry clauses need "no entry names `g`". The counting calls at `g` give
`Count(c, g) == 0`, and one `forall` statement per directory calls `Named` in its body.

## Traps

- **Raise the link count first.** Writing `dst` before `f`'s `nlink + 1` leaves a crash state where
  two entries name `f` and its `nlink` counts one of them: the proof fails at `Early`'s `forall`
  statement. That state is a real bug: unlinking one name would free a file that still has the
  other.
- **Do not drop `a` before `b` is on disk.** With `src` written first, a crash can leave `f` named
  by nothing: `Early`'s `Preserved(…)` fails on its last clause.
- **Raise the link count, and nothing else.** The first write must keep `t[f].blocks`. Another set
  there still ends in the right final disk, but a crash after that write leaves `f` with the wrong
  blocks: `Early`'s `Preserved(…)` fails on its clause about blocks.
- **Free the inode before its blocks.** The bitmap written before the final inode table leaves `g`
  owning blocks marked free: `Late` fails on `LeakOnly`'s last clause.
- **`Names` is opaque.** A set equation about `Names` without `reveal Names();` in that lemma gives
  "assertion might not hold". Do not reveal it in `Early` or `Late`: the counting lemmas carry the
  facts, and the big lemmas stay inside the resource limit.
- **Call `CrashStep` at every index up to the phase's last write.** In `Early`, leaving one out
  (even index 0) gives five errors on the `forall` line, the first "destructor 'inodes' …". In
  `Late` the errors depend on the index: the same destructor error for 3 or 4; for 0, 1 or 2,
  "function precondition could not be proved" at `Count` on the `forall` line and postcondition
  errors related to `LeakOnly`. Either way the verifier no longer knows the crash state. In
  `RenameDone` the call at 0 may go.
- **`Early` covers `k <= 3` only.** Calling it for every `k` gives "a precondition for this call
  could not be proved", related location `requires k <= 3`.
- **`ApplySnoc` carries `{:induction false}`.** Its induction hypothesis is your recursive call.
  The call passes a new disk, so it also needs `decreases ws` (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursive lemma call whose first argument is a new value | `decreases <the sequence>` on its own line | R1 |
| unfold a front-peeling function on `s + [x]` | `assert (s + [x])[1..] == s[1..] + [x];` | R2 |
| the first `k + 1` elements as one more at the end | `assert s[..k + 1] == s[..k] + [s[k]];` | R3 |
| the crash state after `k` writes, for each `k` in a range | `CrashStep(d, p, j)` for every `j` below the range's top | Part 2 |
| use the body of an opaque function | `reveal F();` in the lemma that needs it | R4 |
| the size of a set comprehension after a change | `assert S' == S + {x};` (or `- {x}`, or `== S`), then the size follows | R5 |
| a set has size at least 1 | `assert x in S;` | R6 |
| a `forall` clause of a predicate | `forall x: T \| R(x) ensures Q(x) { L(x); }` | R7 |
| the size of a set comprehension after two changes | one set equation per change | W1 |
| nothing names a freed inode | its counts at 0, then a `forall` statement per directory calling `Named` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
