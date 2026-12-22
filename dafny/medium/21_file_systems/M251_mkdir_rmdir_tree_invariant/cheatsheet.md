# M251 · mkdir and rmdir keep a connected tree: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, `if`, sequences, slices and `+`,
maps (`k in m`, `m[k]`, `m[k := v]`, `m - {k}`), datatypes, `exists` and `forall`; and M248's
file-system model (inode table, `Lookup`, `Walk`). **New here:** `Dir` with a `parent` field; a
tree invariant with an existential ranking map and an existential path per inode; induction on a
path in an `{:induction false}` lemma, with a `decreases` clause you add; the slice identity of
`p + [n]`; naming a known `exists` with `:|`; giving a witness for an `exists` goal; a `forall`
statement that proves a `forall`-of-`exists` clause.

**The model.** `type Ino = nat` (an inode number), `type Name = string` (one path component),
`const ROOT: Ino := 0` (the root directory), and `datatype Option<T> = None | Some(v: T)` (no
standard library here). An inode is `Dir(entries, parent)`, where `entries: map<Name, Ino>` maps
each name in the directory to an inode number and `parent` is the directory that holds it (what
`..` would follow), or `File(size)`. The file system is the inode table `FS = map<Ino, Inode>`.
`Lookup(fs, d, n)` is one directory lookup, and `Walk(fs, cur, p)` follows the names of the path
`p: seq<Name>` from `cur`, peeling the **first** name each time. `TreeWF(fs)` has six clauses:

| Clause | Says | Rules out |
|---|---|---|
| `ROOT in fs && fs[ROOT].Dir? && fs[ROOT].parent == ROOT` | the root is a directory and its own parent | no root |
| entry targets | every entry names an inode in `fs`, never `ROOT` | dangling entries; a link back to the root |
| parents | a child directory's `parent` is the directory whose entry names it | a wrong `..` |
| no two entries | two entries naming the same directory are the same entry | hard links to directories |
| `exists depth :: Ranked(fs, depth)` | some `depth: map<Ino, nat>` covers `fs` and grows strictly along every entry | cycles (a directory inside itself) |
| `forall i :: i in fs ==> Reachable(fs, i)` | every inode has a path from `ROOT`: `exists p :: Walk(fs, ROOT, p) == Some(i)` | orphans cut off from the tree |

`Mkdir(fs, d, n, f)` adds the entry `n -> f` to `d` and the new inode `f` as `Dir(map[], d)`.
`Rmdir(fs, d, n)` removes the entry `n` from `d` and the inode it names (written `c` below),
which the lemma requires to be an empty directory.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M251` checks that. To try a step
of the exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma (or of an `if` branch) the known facts do not give the `ensures` | the missing recursive call (R2), slice identity (R3) or witness (R5) |
| … + related location: this proposition could not be proved | that `ensures` is a predicate, and the line shown is the clause of its body that failed (here often the `exists depth` line of `TreeWF`) | prove that clause: for an `exists`, a witness (R5) |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call does not make Dafny's guessed measure (the parameters, in order) smaller | `decreases \|p\|` after `// END SPEC` (R1) |
| possible violation of postcondition of forall statement | the body of `forall x \| R(x) ensures Q(x) { … }` does not prove `Q(x)` | the lemma call inside the body (R6) |
| assertion might not hold (+ related location: a line of a predicate) | the asserted predicate fails at that clause | a different witness, or the fact the clause needs |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists | name something that does exist: here a path of the parent `d`, not of the new `f` |

---

## Part 1 · `MkdirKeepsWalks`

Statement: a walk that worked in `fs` works in `fs' = Mkdir(fs, d, n, f)` and ends at the same
inode; and if it ended at `d`, then one more name, `n`, reaches `f`. Induction on `p`: the lemma
calls itself on the inode that `p[0]` leads to and on `p[1..]`. That is the shape of `Walk`
itself, which peels the first name.

### Induction on a path

**R1 · `decreases |items|` on a lemma that calls itself** changes the **goal list**: each
recursive call must make `|items|` smaller, instead of Dafny's guess. With no `decreases`, the
measure of a lemma is its parameters in order, here `(prices, credit, items, r)`. The call changes
`credit` first, and `credit - price` need not be smaller, so the guess fails even though `items`
shrinks. `{:induction false}` stops Dafny from proving such a lemma by itself, so the recursive
call is what proves it. In the exercise the walk lemmas call themselves with a new `cur`, which
comes before `p`. The frozen header ends at `// END SPEC`, so the clause goes on its own line
between `// END SPEC` and `{`. Placeholders: the price list `prices`, the shopping list `items`,
the ghost function `Pay`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|items\|` | ✗ termination `R1_measure(prices, credit - prices[items[0]], items[1..], r);` |

**R2 · the recursive call `L(…, items[1..], …)`** in an `{:induction false}` lemma changes the
**context**: `L`'s `ensures` becomes known for the rest of the list, which is the induction
hypothesis. `Pay` unfolds one item by itself, so the hypothesis for `items[1..]` gives the goal for
`items`. Here a new item `k` on the price list leaves every old purchase as it was: no old list
buys `k` (an item with no price gives `Bad`), which the first probe shows is known. The second
probe is the hypothesis itself, unknown before the call. In the exercise, the first name of the
path plays the first item: the old walk worked, so `cur` is a directory with an entry `p[0]`, and
that entry is unchanged in `fs'` (`n` was not in `d`, and `f` was not in `fs`). Placeholders: the
new item `k` with price `v`.

| Experiment | Verifier |
|---|---|
| probe `assert items[0] != k;` | ✓ known |
| probe `assert Pay(prices[k := v], credit - prices[items[0]], items[1..]) == Ok(r);` | ✗ unknown |
| off R2 `R2_newItem(prices, k, v, credit - prices[items[0]], items[1..], r);` | ✗ postcondition `ensures Pay(prices[k := v], credit, items) == Ok(r)` |

### One more name at the end

**R3 · `assert (items + [x])[1..] == items[1..] + [x];`** changes the **context**: the two
sequences are compared element by element and are equal, so `Pay` of the left side can be
rewritten as `Pay` of the right side, which is what the recursive call is about. Dafny knows
`(items + [x])[0] == items[0]` by itself (the probe), but not what is left after dropping it.
Here: buying one more item `x` after a list costs `x`'s price. In the exercise this is the second
`ensures`, about `p + [n]`. Placeholders: the extra item `x`.

| Experiment | Verifier |
|---|---|
| probe `assert (items + [x])[0] == items[0];` | ✓ known |
| off R3 `assert (items + [x])[1..] == items[1..] + [x];` | ✗ postcondition `ensures Pay(prices, credit, items + [x]) == Ok(r - prices[x])` |

### Worked combination

**W1 · R1 + R2 + R3 on a different shape:** buying two lists one after the other. `Pay` of
`items + more` is `Pay` of `more` from what `items` leaves. The induction is on the first list
(R1, R2); the appended part is a whole sequence, so the slice identity is
`(items + more)[1..] == items[1..] + more` (R3); and the empty case needs its own identity,
`items + more == more`, because here the conclusion is an equation between two `Pay`s, not a
fixed result.

| Experiment | Verifier |
|---|---|
| off W1 `decreases \|items\|` | ✗ termination `W1_then(prices, credit - prices[items[0]], items[1..], more, r);` |
| off W1 `W1_then(prices, credit - prices[items[0]], items[1..], more, r);` | ✗ postcondition `ensures Pay(prices, credit, items + more) == Pay(prices, r, more)` |
| off W1 `assert (items + more)[1..] == items[1..] + more;` | ✗ postcondition `ensures Pay(prices, credit, items + more) == Pay(prices, r, more)` |
| off W1 `assert items + more == more;` | ✗ postcondition `ensures Pay(prices, credit, items + more) == Pay(prices, r, more)` |

In the exercise the empty case needs nothing: with `p == []`, `p + [n]` is `[n]` and the walk is
one lookup, which Dafny unfolds by itself.

## Part 2 · `RmdirKeepsWalks`

Statement: a walk that worked in `fs` and did not end at `c` works in `Rmdir(fs, d, n)` and ends
at the same inode. The same induction as Part 1 (R1, R2), with no slice identity: there is no
appended name. The first lookup of the walk is unchanged in the new table, because it does not go
to `c`: `c` has no entries, so a walk that enters `c` stops there and ends at `c`, and the walk
ends at `i`, which is not `c`. The verifier sees this by itself from the requires.

## Part 3 · `MkdirKeepsTree`

Statement: `Mkdir` keeps `TreeWF`. Four clauses are proved by the verifier by itself. The two left
are the `exists depth` clause and `Reachable`, a `forall` of an `exists`. Both work the same way:
name what the old tree had (R4), and build the new one from it (R5, R6).

### Naming and giving witnesses

**R4 · `lvl :| Levels(boss, lvl);`** changes the **context**. From a known `exists` (here the
`requires`, through the predicate `Ranks`), it takes a name `lvl` with `Levels(boss, lvl)` known,
and nothing else about `lvl`. Usually you declare and choose at once,
`var lvl :| Levels(boss, lvl);`; the guide declares `lvl` first only so that the file resolves
with the step commented out. In the exercise you name the old depth map from `TreeWF(fs)` in the
same way, and inside the `forall` statement an old path. Placeholders: the org chart `boss`
(employee to manager) and the level map `lvl`.

| Experiment | Verifier |
|---|---|
| probe `assert Levels(boss, lvl);` | ✗ unknown |
| off R4 `lvl :\| Levels(boss, lvl);` | ✗ assertion `assert Levels(boss - {e}, lvl);` |

The line after the step is an R5 witness, and it is needed too: naming `lvl` does not put the
term `Levels(boss - {e}, lvl)` into the proof.

**R5 · `assert P(t);` before an `exists x :: P(x)` goal** changes the **context**. The verifier
never invents a witness: it looks for a term `P(t)` already in the proof, and a name `t` on its
own is not enough. The assert proves `P` at the concrete `t` and puts the term in. Here `t` is an
updated map, `lvl[e := lvl[b] + 1]`: the new hire `e` gets the level just above their manager `b`,
and every other level stays. The old map alone fails (the probe): `e` has no level in it. In the
exercise the new directory `f` gets `depth[d] + 1`. Placeholders: the new hire `e`, the manager
`b`.

| Experiment | Verifier |
|---|---|
| probe `assert Levels(boss[e := b], lvl);` | ✗ unknown |
| off R5 `assert Levels(boss[e := b], lvl[e := lvl[b] + 1]);` | ✗ postcondition `ensures Ranks(boss[e := b])` |

### A forall of exists

**R6 · `forall x | R(x) ensures Q(x) { … }`** changes the **context**. It proves `Q(x)` for an
arbitrary `x` with `R(x)`; inside, `x` is a fixed name, so `:|` and lemma calls at `x` work. Then
`forall x :: R(x) ==> Q(x)` is known. Here `Q` is an `exists` (`Left`: some shopping list leaves
`r`). Inside, name the old list (R4) and call R2's lemma on it: its `ensures` mentions
`Pay(prices[k := v], credit, items)`, and that term is the witness, so no assert is needed. In the
exercise, `Reachable(fs', i)` is the `Q`, and `MkdirKeepsWalks`'s `ensures` gives the term: for an
old inode the walk on its old path, and for `f` the walk on `p + [n]`, with `p` a path of `d`.
Placeholders: the set of balances `rs`, the predicate `Left`.

| Experiment | Verifier |
|---|---|
| probe `assert Left(prices[k := v], credit, r);` | ✗ unknown |
| off R6 `R2_newItem(prices, k, v, credit, items, r);` | ✗ forall postcondition `forall r: int \| r in rs ensures Left(prices[k := v], credit, r) {` |

### Worked combination

**W2 · R4 + R5 on a different shape:** an employee `e` who manages nobody moves to a new manager
`b`. The old map is named (R4); the witness **overwrites** `e`'s level instead of adding one (R5).
That is safe because nobody's level depends on `e`'s (`e` manages nobody) and `b`'s own level does
not change (`b` is not `e`). Here the `:|` is not a step: it is written in the usual one-line form.

| Experiment | Verifier |
|---|---|
| off W2 `assert Levels(boss[e := b], lvl[e := lvl[b] + 1]);` | ✗ postcondition `ensures Ranks(boss[e := b])` |

## Part 4 · `RmdirKeepsTree`

Statement: `Rmdir` keeps `TreeWF` when `c` is an empty directory. The same two clauses need
you, and both are simpler than in Part 3. The old depth map still ranks the smaller table, but
you still assert it (R5 with the name from R4), because the verifier needs the term
`Ranked(fs', depth)`. For `Reachable`, every
inode of the new table is an old inode other than `c`, so its old path (R4) and one call of
`RmdirKeepsWalks` inside the `forall` statement (R6) do it. That no entry still names `c` follows
by itself from the "no two entries" clause.

## Traps

- **`{:induction false}` on the walk lemmas.** With `decreases |p|` added and the attribute
  removed, Dafny proves `RmdirKeepsWalks` by automatic induction with an empty body. The attribute
  is frozen so that you write the induction.
- **`{:isolate_assertions}` on the TreeWF lemmas.** It makes Dafny check each assertion, and each
  clause of `TreeWF` in the `ensures`, as its own proof. Without it, the four clauses that the
  verifier proves by itself share one resource budget. The reference solution of `RmdirKeepsTree`
  then runs out of resource at the strict limit (5M, half of your 10M) that reference solutions
  are checked at; `MkdirKeepsTree` still fits. It is frozen; you need do nothing about it.
- **The `decreases` clause goes after `// END SPEC`.** The header above it is frozen. Without
  `decreases |p|` the recursive call reports "cannot prove termination": the call changes `cur`,
  which comes before `p` among the parameters.
- **The slice identity for `p + [n]` is needed.** M248's `Walk(fs, cur, p[i..])` unfolds one name
  by itself, but `(p + [n])[1..]` is not seen as `p[1..] + [n]` without the assert.
- **The new directory has no old path.** `var p :| Walk(fs, ROOT, p) == Some(f);` fails with
  "cannot establish the existence of LHS values…": `f` was not in `fs`. Take a path of its parent
  `d` and use `MkdirKeepsWalks`'s second `ensures` for `p + [n]`.
- **The old depth map is not a witness for Mkdir.** `assert Ranked(fs', depth);` fails twice: `f`
  has no depth, and the new entry `d -> f` needs `depth[d] < depth[f]`. Update the map at `f`.
- **A named map is not a witness yet.** After `var depth :| Ranked(fs, depth);`, Rmdir's
  `exists depth` clause still fails until you assert `Ranked(fs', depth)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma that calls itself with a changed argument before `p` | `decreases \|p\|` on its own line after `// END SPEC` | R1 |
| induction on a path | `if \|p\| > 0 { var c := <child of p[0]>; L(…, c, p[1..], …); }` | R2 |
| unfold a front-recursive function on `p + [n]` | `assert (p + [n])[1..] == p[1..] + [n];` | R3 |
| … on `p + q` | `assert (p + q)[1..] == p[1..] + q;` and, when `p == []`, `assert p + q == q;` | W1 |
| use a known `exists x :: P(x)` | `var x :\| P(x);` | R4 |
| prove `exists x :: P(x)` | `assert P(t);` for a concrete `t`, or a lemma whose `ensures` mentions `P(t)` | R5, R6 |
| a witness map with one key changed | `m[k := m[j] + 1]` (a new key, or an old key nothing depends on) | R5, W2 |
| prove `forall x :: R(x) ==> Q(x)` with work per `x` | `forall x: T \| R(x) ensures Q(x) { … }` | R6 |
| a walk that survives a change to the table | an induction lemma on the path, called at `ROOT` and the old path | R2, R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
