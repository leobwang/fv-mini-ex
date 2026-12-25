# E062 · Leaves of a rose tree: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `ensures`, a `datatype` with named fields
(`datatype D = D(x: int, …)`, read as `d.x`), sequences (`s[0]`, `s[1..]`, `|s|`, `[]`), and a
recursive function whose `ensures` is known at its own recursive call.
**New here:** a datatype nested through a sequence (a tree whose children are a `seq` of trees),
a mutually recursive pair of functions (one for a tree, one for a forest), and the default
termination rule that accepts both with no `decreases` clause.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E062` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value on that path breaks the `ensures`; for a function in a mutual pair, often because the other function's `ensures` does not supply the fact needed | add or fix the case on that path, or the `ensures` of the function called there |
| cannot prove termination; try supplying a decreases clause | at this call the argument is not known to be a part of the caller's argument (with no `decreases` clause, Dafny compares the parameters) | call on a part: `t.kids`, `ts[0]`, `ts[1..]`; not on a sequence or node built around the argument |
| decreases clause might not decrease | an explicit `decreases` clause does not go down at this call; in a mutual pair the two functions' measures are compared too, and a number cannot be compared with a tree | delete the clause and let the default compare the parameters |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Leaves` and `LeavesAll`

Statement: `datatype Rose = Node(val: int, kids: seq<Rose>)` is a rose tree: a node holds a value
and any number of child trees, kept in a sequence (a **forest**). `Size(t)` counts the nodes of `t`,
`SizeAll(ts)` those of a forest. A **leaf** is a node with no kids. `Leaves(t)` must count the leaves
of `t`, `LeavesAll(ts)` those of a forest, with `1 <= Leaves(t) <= Size(t)`,
`LeavesAll(ts) <= SizeAll(ts)`, a nonempty forest having a leaf, and the test `Example`: the tree
1 → (2, 3 → (4)) has the 2 leaves 2 and 4. The frozen lemma `Counts` says the same for every tree
and forest: one equation each for a leaf, a node with kids, the empty forest, and a forest
`[t] + ts` (first tree `t`, rest `ts`). Its proof is given.

### A tree and its forest

**R1 · a mutually recursive pair over a datatype nested through `seq`** changes the **goal list**.
A type such as `datatype Dir = Dir(files: nat, subs: seq<Dir>)` holds a sequence of itself, not
itself directly. A function on it comes as a **pair**: one for a tree, one for a forest (a
`seq<Dir>`), each calling the other, and the forest one walks the sequence like any sequence
function (`ds[0]`, then `ds[1..]`). Every call adds a **termination** goal, and with no `decreases`
clause Dafny proves it by comparing the parameters: the call's argument must be a *part* of the
caller's. `d.subs` is a part of `d`, `ds[0]` is an element and so a part of `ds`, and `ds[1..]` is
shorter than `ds`. A sequence or node built *around* the argument (`[d]`, `Dir(0, ds)`) is not.
Every call also puts the callee's `ensures` into the **context**, the calls inside the pair
included: that is induction over the tree, done by the two functions themselves. Placeholders:
`Dirs(d)`/`DirsAll(ds)` count directories (as `Size`/`SizeAll`), and
`R1_Empty(d)`/`R1_EmptyAll(ds)` count the directories with no files, bounded by `Dirs`/`DirsAll`.

| Experiment | Verifier |
|---|---|
| probe `assert R1_EmptyAll(d.subs) <= DirsAll(d.subs);` | ✓ known |
| probe `assert R1_EmptyAll([d]) >= 0;` | ✗ termination `assert R1_EmptyAll([d]) >= 0;` |
| off R1 `ensures R1_EmptyAll(ds) <= DirsAll(ds)` | ✗ postcondition `ensures R1_Empty(d) <= Dirs(d)` |
| probe `decreases \|ds\|` | ✗ termination `(if d.files == 0 then 1 else 0) + R1_EmptyAll(d.subs)` · ✗ termination `R1_Empty(ds[0]) + R1_EmptyAll(ds[1..])` |
| probe `assert R1_Empty(Dir(0, ds)) >= 0;` | ✗ termination `assert R1_Empty(Dir(0, ds)) >= 0;` |

The first probe sits in the tree function: the forest function's `ensures` at `d.subs` is known
there, because `R1_EmptyAll(d.subs)` is a call on a part of `d`. Without the forest's `ensures`
(the step), the tree function loses that fact and its own bound fails; the forest function then
has no bound to prove, so it reports nothing. The `[d]` and `Dir(0, ds)` probes call the other
function on something bigger than the argument: "cannot prove termination". The `decreases |ds|`
probe is the natural reflex for a sequence function, and it breaks the pair: the call in the tree
function gets "cannot prove termination" (a number `|d.subs|` cannot be compared with the tree
`d`), and the call `R1_Empty(ds[0])` gets "decreases clause might not decrease".

### Worked combinations

**W1 · R1 for lemmas:** a mutually recursive pair of lemmas, one for a tree and one for a forest,
proving `Dirs(d) <= Files(d) + R1_Empty(d)` (every directory holds a file or is empty; `Files`
counts files). The tree lemma calls the forest lemma on `d.subs`; the forest lemma calls the tree
lemma on `ds[0]` and itself on `ds[1..]`. The same termination rule applies, with no `decreases`.
Both lemmas carry `{:induction false}`, which stops Dafny from trying an induction of its own, so
every call is needed.

| Experiment | Verifier |
|---|---|
| off W1 `W1_all(d.subs);` | ✗ postcondition `ensures Dirs(d) <= Files(d) + R1_Empty(d)` |
| probe `W1_all([d]);` | ✗ termination `W1_all([d]);` |
| off W1 `W1_tree(ds[0]);` | ✗ postcondition `ensures DirsAll(ds) <= FilesAll(ds) + R1_EmptyAll(ds)` |
| off W1 `W1_all(ds[1..]);` | ✗ postcondition `ensures DirsAll(ds) <= FilesAll(ds) + R1_EmptyAll(ds)` |
| probe `W1_tree(Dir(0, ds));` | ✗ termination `W1_tree(Dir(0, ds));` |

The exercise is R1 again, without lemmas: `Leaves` calls `LeavesAll` on `t.kids`, `LeavesAll`
calls `Leaves` on `ts[0]` and itself on `ts[1..]`, and the bounds come from the `ensures` of
those calls.

## Traps

- **The leaf case is the base case.** `Leaves(t) = LeavesAll(t.kids)` alone gives a leaf 0 leaves,
  and `1 <= Leaves(t)` fails. `1 + LeavesAll(t.kids)` passes both bounds but counts the inner nodes
  too: `Example` catches it (its `== 2` fails, the value is 4), and so does `Counts`.
- **No `decreases` clause.** The default (compare the parameters, a part is smaller than the whole)
  is exactly what the pair needs. `decreases |ts|` on `LeavesAll` makes the call in `Leaves`
  fail ("cannot prove termination") and the call `Leaves(ts[0])` fail ("decreases clause might not
  decrease"): an integer measure cannot be compared with the tree `t`.
- **The checker cannot force the mutual call.** `LeavesAll` may also look into `ts[0].kids` by
  itself (`if |ts[0].kids| == 0 then 1 else LeavesAll(ts[0].kids)`) and never call `Leaves`; that
  verifies too, since `ts[0].kids` is a part of `ts`. The exercise asks for the pair because topics
  03 and 08 use tree/forest pairs of functions and lemmas; R1 and W1 show the shape.
- **The bounds alone do not define `Leaves`.** They allow other values. `Example` pins one tree, and
  `Counts` pins every tree: it has one equation for each way a tree or a forest is built.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a tree with any number of children | `datatype Rose = Node(val: int, kids: seq<Rose>)` | R1 |
| a function on such a tree | a pair: `F(t)` calls `FAll(t.kids)`, `FAll(ts)` calls `F(ts[0])` and `FAll(ts[1..])` | R1 |
| the forest case | `if \|ts\| == 0 then 0 else F(ts[0]) + FAll(ts[1..])` | R1 |
| termination of the pair | nothing: the default accepts calls on `t.kids`, `ts[0]`, `ts[1..]` | R1 |
| a fact about the pair, by induction | an `ensures` on each function; each is known at the other's calls | R1 |
| the same as lemmas | `lemma {:induction false} L(t)` calls `LAll(t.kids)`; `LAll(ts)` calls `L(ts[0]); LAll(ts[1..]);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
