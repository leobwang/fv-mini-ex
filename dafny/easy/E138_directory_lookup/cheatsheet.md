# E138 · Directory lookup: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** functions with `ensures` (a body that is one expression); maps, `k in m` and the
lookup `m[k]` behind it; datatypes, the discriminator `d.C?` and a field `d.f` behind it; an option
type (E113). **New here:** the inode-table model of this topic, a field of a map value
(`fs[d].entries`: two guards, in order), and an option result specified by an iff.

**The model.** Every file-system problem in this topic is built on an **inode table**: a map
`FS = map<Ino, Inode>` from an inode number (`Ino`, a `nat`) to an inode. The root directory is
inode 0 in later problems. A **directory** inode `Dir(entries)` holds its entries, a map from a
name (`Name`, a `string`) to the inode number that name refers to; a **file** inode `File(size)`
has no entries at all. A name inside a directory is one component of a path: paths are already
split into names, and `"."` and `".."` are never entries (only the path resolver of later
problems interprets them). `Lookup(fs, d, n)` is one step of path resolution: from directory `d`,
follow the name `n`. Results that may be absent are `Option<T>`: `None`, or `Some(value)`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E138` checks that. To try a step of the
exercise, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| element might not be in domain | a map lookup `m[k]` (here `fs[d]` or `fs[d].entries[n]`) where `k in m` is not known | put `k in m &&` to the left of it, or the lookup in the then-branch of `if k in m` |
| destructor 'entries' can only be applied to datatype values constructed by 'Dir' | a field `fs[d].entries` is read where `fs[d].Dir?` is not known | put `fs[d].Dir? &&` to the left of it (and `d in fs &&` to the left of that) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the branch the error points to builds the wrong result: a `None` where the test holds, a `Some` where it does not (first `ensures`), or a `Some` with the wrong value (second `ensures`) | make the `if` test exactly the right side of the iff; read the value off the second `ensures` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Lookup`

Statement: `Lookup(fs, d, n)` returns `Some(i)` when `d` is an inode of `fs`, that inode is a
directory, and it has an entry named `n`, with `i` the inode number of that entry; otherwise
`None`. The first `ensures` says when the result is a `Some` (an iff, so both directions); the
second says which value it carries. Together they pin `Lookup` completely.

### Guards for a field of a map value

**R1 · `m[k].f` (a field of a map value)** changes the **goal**: it adds two goals, `k in m` for
the lookup and `m[k].C?` for the field (`C` is the constructor that has the field `f`). A test
`A && B && C` is the guard that supplies them, because each conjunct is checked knowing the ones
to its *left*. So the order is fixed: the key exists, the value has the right constructor, then
whatever reads the field (`fd in pt[p].fds`, or in the exercise `n in fs[d].entries`). A
discriminator `d.C?` needs only `d`, and ruling out the other constructor decides it.
Placeholders: the process table `pt: PT = map<int, Proc>`, with `Proc = Running(fds) | Zombie(status)`
and `fds: map<int, nat>` a descriptor table; `p` a process ID, `fd` a descriptor number.

| Experiment | Verifier |
|---|---|
| probe `var t := pt[p].fds;` | ✗ unknown: "element might not be in domain" and "destructor 'fds' can only be applied to datatype values constructed by 'Running'" |
| probe `var t := if p in pt then pt[p].fds else map[];` | ✗ unknown: the destructor error only |
| probe `var t := if pt[p].Running? && p in pt then pt[p].fds else map[];` | ✗ unknown: "element might not be in domain" at `pt[p].Running?` |
| probe `var t := if p in pt && pt[p].Running? then pt[p].fds else map[];` | ✓ known |
| probe `var b := p in pt && pt[p].Running? && fd in pt[p].fds;` | ✓ known |
| probe `assert p in pt && !pt[p].Running? ==> pt[p].Zombie?;` | ✓ known |

The third probe has both guards, in the wrong order: the left conjunct is checked first, knowing
nothing. The fifth is the shape of the exercise's test.

### An option result specified by an iff

**R2 · `ensures F(..).Just? <==> c` with the body `if c then Just(e) else Nothing`** changes the
**goal list**: both directions of the iff are goals on both branches. The then-branch knows `c`
and builds a `Just`; the else-branch knows `!c` and builds a `Nothing`; so the iff holds on each
with no step, provided the `if` test is exactly `c`. A second `ensures F(..).Just? ==> F(..).x == e`
reads the value only where there is one (behind the `==>`), and the then-branch's `Just(e)` gives
it. `.Just?` being false is the same as `== Nothing`. Placeholders: the descriptor table
`fds: map<int, nat>`, a descriptor `fd`; `R2_OpenFile(fds, fd)` is the open file behind `fd`.

| Experiment | Verifier |
|---|---|
| off R2 `if fd in fds then Just(fds[fd]) else` | ✗ postcondition `ensures R2_OpenFile(fds, fd).Just? <==> fd in fds` |
| probe `ensures R2_OpenFile(fds, fd) == Nothing <==> fd !in fds` | ✓ known |
| probe `assert R2_OpenFile(map[3 := 70], 3) == Just(70);` | ✓ known |
| probe `assert R2_OpenFile(map[3 := 70], 4) == Nothing;` | ✓ known |
| probe `assert R2_OpenFile(map[3 := 70], 4) == Just(0);` | ✗ unknown |

With the step off the body is just `Nothing`, which breaks the iff's `<==` direction (a
descriptor in the table must give a `Just`). The last probe is why the spec is an iff: a missing
descriptor gives `Nothing`, never a default value such as `Just(0)`.

The exercise combines the two: R2's if-then-else, with R1's three-part guard as its test.

## Traps

- **Guard order is part of the code.** `fs[d].Dir? && d in fs && …` fails with "element might not
  be in domain" even though the same three facts appear: each conjunct may use only the ones to
  its left (R1).
- **Two guards for `fs[d].entries`.** `d in fs` alone makes `fs[d]` legal but not `.entries`: a
  `File` has no entries, and the error is "destructor 'entries' can only be applied to datatype
  values constructed by 'Dir'".
- **A file is not a directory.** Looking a name up "in" a file inode gives `None`, not an error
  value or a `Some`: the iff's right side requires `fs[d].Dir?`.
- **No default values.** Returning `Some(0)` (or any `Some`) for a missing name breaks the first
  `ensures`: `Some` exactly when the entry exists.
- **The value is the entry, not the directory.** `Some(d)` passes the first `ensures` and fails
  the second, which pins the value to `fs[d].entries[n]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a field of a map value, legally | `k in m && m[k].C? && … m[k].f …` (this order) | R1 |
| the other constructor | `!m[k].C?` gives `m[k].D?` (two constructors) | R1 |
| an option result pinned by an iff | `if c then Some(e) else None`, with `c` the iff's right side | R2 |
| read an option's value in a spec | `F(..).Some? ==> F(..).value == …` | R2 |
| "no result" | `F(..) == None`, the same as `!F(..).Some?` | R2 |
| probe inside a function | an extra `ensures` line, or `assert F;` in a lemma | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
| try a step of the exercise | edit a copy, run `tools/check-file <copy>` | |
