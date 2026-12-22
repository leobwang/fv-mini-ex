# H144 · Directory rename keeps the tree acyclic: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas with `requires`/`ensures`, `while` loops with
invariants, `if` and `match`, sequences, slices and `+`, maps (`k in m`, `m[k]`, `m[k := v]`,
`m - {k}`), datatypes, `exists` and `forall`; and the file-system model of M248 and M251 (inode
table, `Lookup`, `Walk`, the depth map of a tree). **New here:** a loop whose measure is a ghost
map named with `ghost var … :|`; a loop invariant that is an `<==>` between two `exists`
predicates; a lemma about one more name at the END of a path and splitting a path at its last
name; refuting an `exists` with a `forall` statement; a witness map built by a map comprehension;
quantified stepping-stone asserts (`assert forall …;`) and `{:isolate_assertions}`, for a proof
that otherwise runs out of resources.

**The model.** `type Ino = nat` (an inode number), `type Name = string` (one path component),
`const ROOT: Ino := 0` (the root directory), `datatype Option<T> = None | Some(v: T)` and
`datatype Result<T> = EINVAL | Ok(value: T)` (no standard library here). An inode is
`Dir(entries, parent)`, where `entries: map<Name, Ino>` maps each name in the directory to an
inode number and `parent` is the directory that holds it (what `..` would follow), or
`File(size)`. The file system is the inode table `FS = map<Ino, Inode>`. `Lookup(fs, d, n)` is
one directory lookup, and `Walk(fs, cur, p)` follows the names of the path `p: seq<Name>` from
`cur`, peeling the **first** name each time. `Ranked(fs, depth)`: `depth: map<Ino, nat>` covers
`fs`, and `depth[d] < depth[t]` for every entry of a directory `d` naming `t`. `TreeWF(fs)` has
six clauses:

| Clause | Says | Rules out |
|---|---|---|
| `ROOT in fs && fs[ROOT].Dir? && fs[ROOT].parent == ROOT` | the root is a directory and its own parent | no root |
| entry targets | every entry names an inode in `fs`, never `ROOT` | dangling entries; a link back to the root |
| parents | a child directory's `parent` is the directory whose entry names it | a wrong `..` |
| named by the parent | every other directory's `parent` is a directory in `fs` with an entry naming it | a `..` that points at a stranger |
| one name per child | two names in one directory never name the same child directory (with "parents": no directory has two entries at all) | hard links to directories |
| `exists depth :: Ranked(fs, depth)` | some depth map grows along every entry | cycles (a directory inside itself) |

`AncestorOrSelf(fs, c, x)` is `exists p :: Walk(fs, c, p) == Some(x)`: `x` is `c` or lies in
`c`'s subtree. `Move(fs, sd, sn, dd, dn)` is the directory move of `rename(2)`: `c =
fs[sd].entries[sn]` loses its entry in `sd`, gains the entry `dn` in `dd`, and its parent becomes
`dd`. If `dd` lies inside `c`, the moved subtree would hang from itself, cut off from the root:
Linux returns `EINVAL`, and so must `Rename`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a quoted message for a probe that is rejected on purpose |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location. Every row is a result the verifier really gives on `guide.dfy`;
`tools/guide_sync.py dafny H144` checks that. To try a step of the exercise, copy `solution.dfy`
or your own file and run `tools/check-file <copy>` on it: the SKELETONs list what each missing
step reports.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that return (or at the end of an `if` branch) the known facts do not give the `ensures` | the missing recursive call or slice identity (R1), split (R2), witness (R3) |
| … + related location: this proposition could not be proved | the `ensures` is a predicate, and the line shown is the clause of its body that failed (often the `exists depth` line of `TreeWF`) | prove that clause: for an `exists`, a witness (R3) |
| possible violation of postcondition of forall statement | the body of `forall x \| R(x) ensures Q(x) { … }` does not prove `Q(x)` | the lemma call inside the body (R5, R9) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | the lemma call in the body (here AncestorViaParents) |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma is called where its `requires` is not known | an invariant that carries the fact, or the step that proves it |
| element might not be in domain | a map lookup `m[k]` (also in a `decreases`) where `k in m` is not known | an invariant such as `x in fs` |
| cannot prove termination; try supplying a decreases clause (for the loop) | no measure, or the guessed one does not shrink | `decreases depth[x]` (R8), `decreases \|p\|` |
| Verification out of resource | the verifier gave up within the resource limit. Here it almost always means a goal that is not provable from what is known (a missing witness, invariant, stepping stone or `decreases`): the verifier kept searching instead of reporting it. The same missing step can give a named error in one proof and this in another | the missing step named in the SKELETON's checkpoints |
| return statement is not allowed in this context (because it is guarded by a specification-only expression) | compiled code branched on a ghost predicate such as `AncestorOrSelf` | decide with compiled data (the loop over `parent` fields) |
| Warning: unusual indentation in body of forall (or: in left-hand / right-hand operand of ==>); do you perhaps need parentheses? | only the layout of a multi-line formula is at fault, but a warning fails `./check` (`TODO`, although it prints `0 errors`) | start a new line right after the `::`, another at the `==>`, and indent what follows it deeper than the `==>` (R6) |
| ghost variables such as h are allowed only in specification contexts | compiled code read a ghost variable | use it only in invariants, asserts and `decreases` (R7) |

---

## Part 1 · `WalkSnoc` (milestone)

Statement: `Walk(fs, cur, p + [n])` is `Walk(fs, cur, p)` followed by one lookup of `n` (and
`None` if the walk of `p` already failed). `Walk` peels the first name, so a fact about the last
name is an induction on `p` (recursive call on `p[1..]`).

### One more step at the back

**R1 · a lemma about `ms + [m]`, by induction on `ms`** changes the **context** where it is
called: its `ensures` says what one more step at the end does. Two steps make the induction go
through. The slice identity `(ms + [m])[1..] == ms[1..] + [m]` lets `Ride(f, ms + [m])` unfold
one press and be compared with the rest; Dafny does not see it by itself. The recursive call on
`ms[1..]` is the induction hypothesis (`{:induction false}` turns off Dafny's own). The lemma
needs `decreases |ms|`, because the call changes `f`, which comes before `ms`. Placeholders: the
lift `Ride(f, ms)` (front-recursive, like `Walk`), one press `Press(e, m)`.

| Experiment | Verifier |
|---|---|
| off R1 `assert (ms + [m])[1..] == ms[1..] + [m];` | ✗ postcondition `ensures Ride(f, ms + [m]) == Press(e, m)` |
| off R1 `R1_oneMore(Press(f, ms[0]).floor, ms[1..], m, e);` | ✗ postcondition `ensures Ride(f, ms + [m]) == Press(e, m)` |

In the exercise the conclusion is an equation with a `match` on `Walk(fs, cur, p)`, so it covers
the failing walk too, and the body matches on `Lookup(fs, cur, p[0])`: on `None` both sides are
`None` with no step.

### Worked combination

**W1 · R1 + R3 + R5 on another shape:** `Reach` is transitive. The lemma appends a whole second
ride `ns`, not one press, so its slice identity is `(ms + ns)[1..] == ms[1..] + ns`, and the empty
case needs `ms + ns == ns`. Then two named rides and the joined ride as the witness.

| Experiment | Verifier |
|---|---|
| off W1 `decreases \|ms\|` | ✗ termination `W1_then(Press(f, ms[0]).floor, ms[1..], ns, e);` |
| off W1 `assert (ms + ns)[1..] == ms[1..] + ns;` | ✗ postcondition `ensures Ride(f, ms + ns) == Ride(e, ns)` |
| off W1 `W1_then(Press(f, ms[0]).floor, ms[1..], ns, e);` | ✗ postcondition `ensures Ride(f, ms + ns) == Ride(e, ns)` |
| off W1 `assert ms + ns == ns;` | ✗ postcondition `ensures Ride(f, ms + ns) == Ride(e, ns)` |
| off W1 `W1_then(f, ms, ns, g);` | ✗ postcondition `ensures Reach(f, k)` |

## Part 2 · `AncestorViaParents` (milestone)

Statement: for a directory `x` that is neither `c` nor `ROOT`, `x` lies in `c`'s subtree exactly
when its parent does. One `if` per direction. Left to right: the path to `x` is not empty, so it
ends with a last name; the walk of the rest ended at a directory whose entry names `x`, and the
"parents" clause makes that directory `fs[x].parent`. Right to left: extend the parent's path by
the parent's entry that names `x` ("named by the parent" clause).

### Splitting at the last name

**R2 · `assert ms == q + [m];`** with `q, m` the front part and the last element of a nonempty
`ms` changes the **context**: R1's lemma speaks about the written sequence `q + [m]`, and the
verifier rewrites `Ride(f, ms)` into it only after this extensionality step. The probe shows the
lemma's fact is there before the step; the goal about `ms` is not. Placeholders:
`q, m := ms[..|ms| - 1], ms[|ms| - 1]`.

| Experiment | Verifier |
|---|---|
| probe `assert Ride(f, q + [m]) == At(g);` | ✓ known |
| off R2 `assert ms == q + [m];` | ✗ postcondition `ensures Ride(f, ms) == At(g)` |

In the exercise the same assert verifies, but `TreeWF`'s quantifiers are in the context and the
verifier searches among them while it compares the sequences: the lemma then uses about half of
the learner's resource limit. The cheap form puts the split in a lemma of its own, which knows
only `|p| > 0`: `ensures p == p[..|p| - 1] + [p[|p| - 1]]`, with an empty body. The caller gets
the equation and pays nothing for the proof.

### Witnesses

**R3 · `assert P(t);` before an `exists x :: P(x)` goal** changes the **context**. The verifier
never invents a witness: it uses a term `P(t)` already in the proof. Assert it at a concrete `t`,
or call a lemma whose `ensures` mentions it (in the exercise, `WalkSnoc(fs, c, p, n)` puts
`Walk(fs, c, p + [n])` in). `assert Q by { assert P(t); }`, with `Q` the `exists`, keeps only `Q`
afterwards, not the witness. The other half of witnesses is `var x :| P(x);`, which names one from
a known `exists` (R7). Placeholder: the empty ride `[]`, which reaches your own floor.

| Experiment | Verifier |
|---|---|
| off R3 `assert Ride(f, []) == At(f);` | ✗ postcondition `ensures Reach(f, f)` |

## Part 3 · `NoWalkEndsAtRoot` (milestone)

Statement: a walk that starts at an inode other than `ROOT` never arrives at `ROOT`, because no
entry names `ROOT`. The same induction as Part 1 (R1): match on the first lookup and call the
lemma on the child, which is an entry target and so not `ROOT`. It carries `{:induction false}`:
without it Dafny proves it with an empty body.

## Part 4 · `ShiftedWitness` (milestone)

Statement: when `dd` is not in `c`'s subtree, some depth map ranks `Move(...)`. The old map fails
only at the new entry `dd -> c`, which needs `depth[dd] < depth[c]`. Raising `c` alone would
break the entries below `c`, so the whole subtree moves down by the same `K = depth[dd] + 1`.
Entries inside the subtree keep their order, entries into the subtree from outside only grow, and
no entry leads out of the subtree (that is the closure fact you prove), so every entry stays
ranked.

### A map built in one expression

**R4 · `map k | k in m :: e`** changes the **context**: the result has exactly the keys of `m`,
and the value `e` at each key `k` (the probe shows the keys). It turns an old witness map into a
new one, here as the witness of an `exists`. Placeholders: the river `down`, altitudes `h`, the
sea `0`, a lift of `K` metres.

| Experiment | Verifier |
|---|---|
| probe `assert forall s: int :: s in h ==> s in (map s \| s in h :: if s == 0 then h[s] else h[s] + K);` | ✓ known |
| off R4 `assert Alt(down, map s \| s in h :: if s == 0 then h[s] else h[s] + K);` | ✗ postcondition `ensures exists h2: map<int, nat> :: Alt(down, h2) && forall s: int :: s in down ==> h2[s] >= K` |

### A forall of exists

**R5 · `forall x | R(x) ensures Q(x) { … }`** changes the **context**. It proves `Q(x)` for an
arbitrary `x` with `R(x)`; inside, `x` is a fixed name, so `:|` and lemma calls at `x` work.
Afterwards `forall x :: R(x) ==> Q(x)` is known. Here `Q` is an `exists`: name a ride to `g` and
extend it by R1. In the exercise, the closure of `c`'s subtree under entries has this shape.

| Experiment | Verifier |
|---|---|
| off R5 `R1_oneMore(f, ms, m, g);` | ✗ forall postcondition `Press(g, m).At? ensures Reach(f, Press(g, m).floor)` |

## Part 5 · `MoveKeepsTree` (milestone)

Statement: when `dd` is not in `c`'s subtree, `Move(...)` is again a tree. Only `sd`, `dd` and `c`
change, and the verifier proves the root and entry-target clauses by itself. You supply the depth
map (Part 4), the "named by the parent" clause (a forall statement, R5, with a case for `c`), and
two stepping stones for the "parents" and "one name per child" clauses.

### A stepping stone

**R6 · `assert forall x :: P(x);`** (no body) changes the **context**: the verifier proves the
quantified fact by itself, once, and then knows it. It splits one large goal into a fact about
each piece (here: each entry of the new table is the new entry or an old one), then the goal. In
the guide the goal is small and needs no help, so the entry has only probes. In the exercise the
lemma runs out of resources without any: the clauses of `TreeWF` about entries would each
rediscover what `Move` did to every entry and every inode. State both: which entries of `fs'` are
old ones, and what every inode keeps (the keys, its kind, and the parent of every directory but
`c`). One of them can be enough: the first alone verifies, the second alone only just, or not at
all if the steps come in another order. Together they make the proof cheap. A stepping stone
longer than one line starts a new line right after its `::` and another at the `==>`, with what
follows indented deeper than the `==>`; other breaks can give the warning "unusual indentation in
…", which fails `./check`.
`{:isolate_assertions}` on the lemma checks each clause of `TreeWF` as its own proof, each with
its own resource budget. Placeholders: a stream `s` redirected into `t`.

| Experiment | Verifier |
|---|---|
| probe `assert forall r: int :: r in down2 && r != s ==> r in down && down2[r] == down[r];` | ✓ known |
| probe `assert forall r: int :: r in down ==> r in down2;` | ✓ known |

## Part 6 · `Rename`

Statement: `Rename` returns `EINVAL` exactly when `dd` is `c` or lies inside `c`, and otherwise
`Ok(Move(...))`, which is a tree. The code may read only compiled data, `fs[x].parent`, so it
climbs from `dd` to the root and stops early at `c`: the climb meets `c` exactly when `dd` is in
`c`'s subtree. The invariant ties the climb to the ghost question; the end turns it into the
answer on each branch.

### A ghost measure

**R7 · `ghost var h :| P(h);`** in a method changes the **context**: from a known
`exists h :: P(h)` it takes a name `h` with `P(h)` known, and nothing else about `h`. `ghost`
makes `h` exist only for the verifier: specs, invariants, asserts and a loop's `decreases` may
read it, compiled code may not (the last probe). Placeholders: `Flows(down)` (some altitude map
exists), `Alt(down, h)`.

| Experiment | Verifier |
|---|---|
| probe `assert h[down[s]] < h[s];` | ✓ known |
| probe `assert s in h;` | ✓ known |
| probe `n := h[s];` | ✗ "ghost variables such as h are allowed only in specification contexts" |

**R8 · `decreases h[x]`** on a loop changes the **goal list**: every pass must make `h[x]`
smaller, and the measure may be ghost (it is never compiled). For a guard such as `x != 0` Dafny
guesses no measure, so without it the loop fails its termination goal. The step to `down[x]` (in
the exercise, to `fs[x].parent`) lowers the altitude (the depth) by the ranking fact.

| Experiment | Verifier |
|---|---|
| off R8 `decreases h[x]` | ✗ termination `while x != 0` |

### Refuting an exists

**R9 · `forall x ensures Q(x) { L(x); }`** changes the **context**: afterwards `forall x :: Q(x)`
is known, and that is how to prove that no witness exists, since `!exists ms :: Ride(f, ms) ==
At(g)` is `forall ms :: Ride(f, ms) != At(g)`. Inside, a lemma about the one arbitrary ride does
the work; before it, the fact is unknown (the probe). Placeholder: the floor `TOP + 1`, above the
building.

| Experiment | Verifier |
|---|---|
| probe `assert Ride(f, ms) != At(TOP + 1);` | ✗ unknown |
| off R9 `Inside(f, ms);` | ✗ forall postcondition `forall ms: seq<int> ensures Ride(f, ms) != At(TOP + 1) {` |

### Worked combinations

**W2 · R7 + R8 on another shape:** count the hops from `s` to the sea. Each hop drops at least
one metre, so the count is at most `h[s]` for EVERY altitude map. That takes an extra invariant
quantified over all altitude maps, while the measure uses one named map `h0`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall h: map<int, nat> :: Alt(down, h) ==> n + h[x] <= h[s]` | ✗ postcondition `ensures forall h: map<int, nat> :: Alt(down, h) ==> n <= h[s]` |
| off W2 `decreases h0[x]` | ✗ termination `while x != 0` |

**W3 · R3 + R9 on another shape:** an exact description of an `exists`, like the exercise's
`res.EINVAL? <==> AncestorOrSelf(...)`. From a floor inside the building the reachable floors are
exactly `0 .. TOP`: one direction is a witness (a single press), the other refutes every ride,
here by contradiction (name the ride that would exist; a lemma about it gives false).

| Experiment | Verifier |
|---|---|
| off W3 `assert Ride(f, [g - f]) == At(g);` | ✗ postcondition `ensures Reach(f, g) <==> 0 <= g <= TOP` |
| off W3 `Inside(f, ms);` | ✗ postcondition `ensures Reach(f, g) <==> 0 <= g <= TOP` |

The exercise combines them: W2's climb with the `<==>` invariant, R3's witness when the climb
meets `c`, and R9's refutation when it reaches `ROOT`.

## Traps

- **One while loop, no recursion.** The checker cannot enforce it: a compiled recursive search
  would also pass `./check`. The point is the climb over `parent` fields with a ghost measure.
- **`AncestorOrSelf` is ghost.** `if AncestorOrSelf(fs, c, dd) { return EINVAL; }` is rejected
  before verification ("return statement is not allowed in this context …"). Decide with the
  loop; the predicate belongs in invariants and asserts.
- **The measure needs `x in fs`.** `decreases depth[x]` reads the map at `x`; without the
  invariant `x in fs && fs[x].Dir?` you get "element might not be in domain", plus failed
  `requires` of AncestorViaParents.
- **Both ends of the climb need a proof step.** At `c`, the empty path is the witness for
  `AncestorOrSelf(fs, c, c)` (R3); at `ROOT`, a forall statement over all paths refutes it (R9).
  Neither is automatic.
- **"Verification out of resource" is usually a missing step.** With `TreeWF`'s quantifiers in the
  context, a goal that cannot be proved often makes the verifier search until the limit instead of
  failing quickly. Rename and MoveKeepsTree carry `{:isolate_assertions}`, so the message at least
  points at the goal that failed; the SKELETON checkpoints say which step each one needs.
- **Shift the whole subtree, by enough.** Raising only `c`, or shifting every inode, or shifting
  by too little (`K := 1`) can leave an entry unranked: its last assert fails, or ShiftedWitness
  runs out of resources.
- **`{:induction false}` on WalkSnoc and NoWalkEndsAtRoot.** Without it Dafny proves
  NoWalkEndsAtRoot with an empty body; with it, the recursive call you write is the induction.
- **`Walk` unfolds by itself, sequences are not compared by themselves.** Dafny unfolds
  `Walk(fs, cur, p)` one step alone, but does not see that `(p + [n])[1..]` is `p[1..] + [n]`.
  WalkSnoc needs that slice identity (R1), and using it on an arbitrary path needs the split
  `p == q + [last]` (R2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one more name at the end of a front-recursive walk | an `{:induction false}` lemma on `p + [n]`: `assert (p + [n])[1..] == p[1..] + [n];` and the recursive call on `p[1..]` | R1 |
| use such a lemma on a given nonempty `p` | `var q, last := p[..\|p\| - 1], p[\|p\| - 1]; assert p == q + [last];` | R2 |
| prove `exists x :: P(x)` | `assert P(t);`, or a lemma whose `ensures` mentions `P(t)` | R3 |
| use a known `exists x :: P(x)` | `var x :\| P(x);` (in a method: `ghost var`) | R3, R7 |
| a witness map derived from another | `map k \| k in m :: if Q(k) then m[k] + K else m[k]` | R4 |
| prove `forall x :: R(x) ==> Q(x)` with work per `x` | `forall x: T \| R(x) ensures Q(x) { … }` | R5 |
| a big goal that runs out of resources | stepping stones `assert forall x :: …;`, and `{:isolate_assertions}` | R6 |
| a sequence equation that is costly next to `TreeWF` | a small lemma with only that equation, called where it is needed | R2 |
| a loop measure that only the proof knows | `ghost var depth :\| Ranked(fs, depth);` then `decreases depth[x]` | R7, R8 |
| prove `!exists x :: P(x)` | `forall x ensures !P(x) { L(x); }` | R9 |
| a loop that answers an `exists` question exactly | an invariant `Q(start) <==> Q(x)`, then a witness or a refutation at each exit | W2, W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
