# M252 · Link counts equal directory entries: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, maps (`k in m`, `m[k]`, `m[k := v]`),
sets and their size `|S|`, datatypes, `forall` and `if` statements. **New here:** the topic's
inode table with link counts, set comprehensions of pairs, set equations after a map update and
the sizes they give, a forall statement that calls a lemma at every key, and proving "no member"
from a size of 0.

**The model.** `type Ino = nat` (an inode number), `type Name = string` (one name in a
directory), and `const ROOT: Ino := 0` (the root directory; not used in this problem). An inode
is `Dir(entries)`, where `entries: map<Name, Ino>` maps each name in the directory to an inode
number, or `File(nlink, size)`, where `nlink` is the file's **link count**: the number of
directory entries that name it. The file system is the inode table `FS = map<Ino, Inode>`. A
**directory entry** is a pair `(d, n)`: directory `d`, name `n` in it. `Links(fs, i)` is the set
of entries that name inode `i`. `NlinkOK(fs)` is what fsck's link-count pass checks: every entry
names an inode in the table, and every file's `nlink` equals `|Links(fs, i)|`. `Link` is
link(2): a new name for an existing file. `Unlink` is unlink(2): it removes a name, and at the
last name it deletes the inode. A real kernel waits for the last open descriptor to close, which
is the orphan list of M253; open files are not modeled here.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M252` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma the known facts do not give the `ensures` | the set equation (R2) or the lemma calls (R3) that supply the missing size facts |
| Related location: this proposition could not be proved | points into the body of a predicate used by the failing `ensures` (here one of `NlinkOK`'s two conjuncts), at the part that does not hold | look at that conjunct: the counts need R2/R3, "every entry names an inode" needs R4 |
| possible violation of postcondition of forall statement | the body of a `forall … ensures Q { … }` statement does not prove `Q` for an arbitrary pair | the membership assert that puts the contradiction in the proof (R4) |
| assertion might not hold | the asserted fact is not known at that point | the step that supplies it, or a weaker assert (a size before an equation: see Traps) |
| Verification out of resource | the verifier hit the resource limit before finding a proof | prove the set equations in a lemma with a small context (see Traps) |

---

## Part 1 · `LinkOK`

Statement: if `NlinkOK(fs)` holds and you add the entry `n -> i` to directory `d` (with `n` not
yet in `d`, and `i` a file) while adding 1 to `i`'s `nlink`, then `NlinkOK` still holds. The
proof is about sets: the new table changes `Links(_, i)` by exactly one member and leaves every
other link set alone. You state that as one set equation in a helper lemma, and use it for every
inode with one forall statement.

### Sets of pairs

**R1 · `assert (a, b) in S;`** for a comprehension of pairs changes the **context**.
`set s: nat, k: nat | P(s, k) :: (s, k)` is the set of pairs that satisfy `P`; the bound
variables are typed (`s: nat`), and the condition must bound them (`s in sh`, `k in sh[s]`) so the
set is finite. The verifier knows what membership means: `(a, b)` is a member exactly when
`P(a, b)` holds. But it never invents a member: a fact that needs one (the set is not empty, its
size is at least 1) needs the member written down, and the assert does that. Placeholders: the
bookshop `sh: Shop` (shelf number to slot number to title number), the ghost function
`Copies(sh, t)` (the places `(shelf, slot)` that hold title `t`).

| Experiment | Verifier |
|---|---|
| probe `assert Copies(sh, t) != {};` | ✗ unknown |
| off R1 `assert (s, k) in Copies(sh, t);` | ✗ postcondition `ensures \|Copies(sh, t)\| > 0` |

### Set equations and sizes

**R2 · a set equation `assert S' == S + {x};`** changes the **context**. After a map update the
verifier does not compare the old and new comprehensions by itself. The assert makes it compare
them member by member (extensionality), and then it knows the size: `|S + {x}| == |S| + 1` when
`x !in S`, and `|S - {x}| == |S| - 1` when `x in S`, with no further step. Both side conditions
matter: here the `requires` that slot `k` was empty is what makes `(s, k)` new. In the exercise
the same role is played by `n !in fs[d].entries` (for Link) and by `(d, n)` being an entry of `d`
(for Unlink). Placeholders: `Shelve(sh, s, k, t)`, which puts title `t` into slot `k` of shelf
`s`.

| Experiment | Verifier |
|---|---|
| off R2 `requires k !in sh[s]` | ✗ postcondition `ensures \|Copies(Shelve(sh, s, k, t), t)\| == \|Copies(sh, t)\| + 1` |
| probe `assert (s, k) !in Copies(sh, t);` | ✓ known |
| off R2 `assert Copies(Shelve(sh, s, k, t), t) == Copies(sh, t) + {(s, k)};` | ✗ postcondition `ensures \|Copies(Shelve(sh, s, k, t), t)\| == \|Copies(sh, t)\| + 1` |

### Every other key at once

**R3 · `forall u | R(u) { L(u); }`** changes the **context**. The statement calls lemma `L` at
every `u` with `R(u)` at once; afterwards `forall u :: R(u) ==> (L's ensures at u)` is known.
The verifier never applies a lemma that is not called, so before the statement the sizes of the
other titles' sets are unknown. The lemma here, `ShelveOther`, is a set equation proved with an
**empty body**: its context holds only the facts it needs. A forall statement with an empty
body and no lemma proves nothing about sizes. Placeholders: `ShelveOther(sh, s, k, t, u)`
(shelving `t` changes no other title `u`).

| Experiment | Verifier |
|---|---|
| off R3 `ShelveOther(sh, s, k, t, u);` | ✗ postcondition `ensures forall u: nat :: u != t ==> \|Copies(Shelve(sh, s, k, t), u)\| == \|Copies(sh, u)\|` |

### Worked combination

**W1 · R2 + R3:** painting one pixel of a canvas changes two counts at once. `PaintCells` states
how `Paint` changes the pixels of **any** color `u`, as one set equation with an `if` on `u`:
the new color gains `(r, c)`, the old color loses it, every other color keeps its pixels. Its
empty body verifies, because its context is small. One forall statement calls it at every
color (R3). Each color's size then follows from its own equation (R2): `+` for the new color,
`-` for the old one, which `(r, c)` was in. Placeholders: `g: Canvas` (rows of color numbers),
`Cells(g, col)` (the pixels of color `col`), `Paint(g, r, c, col)`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Cells(Paint(g, r, c, col), col)\| == \|Cells(g, col)\| + 1;` | ✗ unknown |
| off W1 `PaintCells(g, r, c, col, u);` | ✗ postcondition `ensures \|Cells(Paint(g, r, c, col), col)\| == \|Cells(g, col)\| + 1` · ✗ postcondition `ensures \|Cells(Paint(g, r, c, col), g[r][c])\| == \|Cells(g, g[r][c])\| - 1` · ✗ postcondition `ensures forall u: nat :: u != col && u != g[r][c] ==> \|Cells(Paint(g, r, c, col), u)\| == \|Cells(g, u)\|` |

In the exercise, only one inode's count changes (`i`'s), and the helper's equation has two
cases, not three. The helper is a set equation about `Links`, and the forall statement goes over
inode numbers `j: Ino`.

## Part 2 · `UnlinkOK`

Statement: if `NlinkOK(fs)` holds and you remove the entry `n` of directory `d`, which names a
file `i`, then `NlinkOK` still holds. When `i` keeps other names, this is Part 1 again with `-`
for `+`. At the last name, `Unlink` deletes `i` from the table, and the first conjunct of
`NlinkOK` (every entry names an inode in the table) becomes the real work: no entry of the new
table may still name `i`.

### No member

**R4 · a forall statement with an `if` and a membership assert** changes the **goal**: to show
that nothing satisfies the condition of a set of size 0, prove it pair by pair, with
`forall s: nat, k: nat | … ensures … { … }`. In the body, the bad case would make `(s, k)` a
member. Asserting that membership (R1's step) puts the member in the proof, where it contradicts
the size 0, so the bad case cannot happen. The probe shows that from `|S| == 0` the verifier
knows `S == {}`; it still needs the member named to use that. Placeholders: the bookshop `sh`,
a title `t` with no copies.

| Experiment | Verifier |
|---|---|
| probe `assert Copies(sh, t) == {};` | ✓ known |
| off R4 `assert (s, k) in Copies(sh, t);` | ✗ forall postcondition `ensures sh[s][k] != t` |

### Worked combination

**W2 · R2 + R4:** a title with exactly one copy, at `(s, k)`, has no copy anywhere else. Taking
the known copy away leaves a set of size 0: assert that size (R2, with `-`). Then, pair by pair,
any copy of the title is a member of `Copies(sh, t)`; assert it (R4). It is in the full set but
cannot be in the size-0 rest, so it must be `(s, k)`.

| Experiment | Verifier |
|---|---|
| off W2 `assert \|Copies(sh, t) - {(s, k)}\| == 0;` | ✗ forall postcondition `ensures s2 == s && k2 == k` |
| off W2 `assert (s2, k2) in Copies(sh, t);` | ✗ forall postcondition `ensures s2 == s && k2 == k` |

The exercise has a different shape: the set of size 0 is `i`'s link set in the **new** table,
which the Unlink helper (R2) and `NlinkOK` give you, and the condition to prove is that every
entry of the new table names an inode that is still in it.

## Traps

- **Prove set equations in a small context.** Writing the Link equations inline in `LinkOK` (an
  assert of the equation for `i`, plus a forall statement with an empty body for the other `j`)
  verifies with `tools/check-file` on most solver seeds. But LinkOK then costs 4M to 7M resource
  units depending on the seed (measured on the solution over 11 seeds: 4.0M to 6.8M, 4 of them
  above 5M), against 0.3M to 1.1M with a helper lemma. The learner limit is 10M; the reference
  solutions must pass at the 5M strict limit, and the inline version sits right at it, passing
  or failing with the seed. Inside LinkOK the set comparison runs next to everything else
  LinkOK knows, `NlinkOK(fs)` with its two quantifiers included; the helper's context holds only
  Link's `requires`. When a proof turns slow or reports "Verification out of resource", move the
  equation into a lemma of its own.
- **Assert the size, not the empty set.** In UnlinkOK's last-link case,
  `assert Links(fs', i) == {};` fails ("assertion might not hold"), while
  `assert |Links(fs', i)| == 0;` verifies: the size is what the helper and `NlinkOK` give in one
  step. R4's probe shows that once the size 0 is known, the empty set follows.
- **A step can look unneeded and still be needed.** Deleting the size assert from the solution
  still verifies on that exact text. Under 20 random solver seeds (a stand-in for small edits
  elsewhere in the file) that version failed 17 times, with "possible violation of postcondition
  of forall statement". The version with the assert failed none. Keep facts the argument uses,
  even when one run passes without them.
- **A forall statement with no `ensures` and an empty body has nothing to trigger on.**
  `forall j: Ino { }` adds "Warning: Could not find a trigger for this quantifier" (warnings
  count as errors here) on top of the counts error. The lemma call in the body, or an `ensures`
  that mentions `j` (as in the inline version above), is what gives the quantifier a trigger.
- **The helper must cover every inode.** Calling it only at `i` (`LinkLinks(fs, d, n, i, i);`), or
  writing the forall statement as `forall j: Ino | j != i`, leaves some file's count unproved:
  "a postcondition could not be proved on this return path", with the related location on the
  counts conjunct of `NlinkOK`.
- **Both branches of Unlink give the same equation.** Deleting the file inode `i` from the table
  removes no directory entry, so the unlinked file's set loses exactly `(d, n)` either way. One
  helper with no case split on `nlink` covers both.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the set of pairs satisfying `P` | `set a: T, b: U \| P(a, b) :: (a, b)`, with `P` bounding `a` and `b` | R1 |
| use a member of a set | `assert (a, b) in S;` | R1 |
| the new set after a map update | `assert S' == S + {x};` (or `- {x}`) | R2 |
| the size after adding / removing one | nothing more: `\|S + {x}\| == \|S\| + 1` if `x !in S`, `\|S - {x}\| == \|S\| - 1` if `x in S` | R2 |
| a set equation that stays cheap | a helper lemma with only the facts it needs, empty body | R3, W1 |
| how an update changes the set of any key | one `ensures` with `if j == i then … else …` | W1 |
| use a lemma at every key | `forall j: T { L(…, j); }` | R3 |
| nothing satisfies `P` when `\|S\| == 0` | `forall a, b \| … ensures … { if bad { assert (a, b) in S; } }` | R4 |
| a set is empty | assert its size `\|S\| == 0` first | R4, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
