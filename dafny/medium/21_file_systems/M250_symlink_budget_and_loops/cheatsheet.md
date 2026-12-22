# M250 · Symlinks: ELOOP is a budget, not a cycle detector: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions, sequences and slices
`s[1..]`, datatypes, maps (`k in m`, `m[k]`). **New here:** the symlink model of this topic
(`Resolve` with a fuel budget, the result datatype), induction with a step of 2, a sequence-identity
assert for an argument the function rebuilds, an induction in which two arguments shrink
together, and calling a general lemma once per value you need.

**The model.** `type Ino = nat` (an inode number), `type Name = string` (one path component),
`const ROOT: Ino := 0` (the root directory). An inode is `Dir(entries)`, where
`entries: map<Name, Ino>` maps each name in the directory to an inode number, `File(size)`, or
`Symlink(target)`, where `target: seq<Name>` is an absolute path (`/b` is `["b"]`). The file
system is the inode table `FS = map<Ino, Inode>`. A result is a `Res`:
`Found(ino) | ENOENT | ENOTDIR | ELOOP`, the errors a Linux `open` returns for a missing name, a
name looked up in a non-directory, and too many symlinks. `Resolve(fs, cur, p, fuel)` reads the
first name of `p` in directory `cur`. A directory or a file there: go on from it with the rest
`p[1..]`. A symlink there: with `fuel == 0` the answer is `ELOOP`; otherwise go on from `ROOT`
with the path `target + p[1..]` and `fuel - 1`. Its `decreases fuel, |p|` says why it
terminates: an expansion lowers the fuel (the path may grow), every other step shortens the path.
`MAXSYMLINKS = 40` is the fuel Linux starts with. The kernel keeps no list of the links it has
followed, so it cannot tell a cycle from a long chain: both give `ELOOP` once the fuel is gone.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is not an `assert` lists the failures it gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M250` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path the known facts do not give the `ensures` | the missing recursive call (R1, R3), a sequence identity (R2), or a lemma call at the right arguments (R4) |
| assertion might not hold | the asserted fact is not known there | for a probe this is the answer "not known"; for a sequence identity, check that it is true (`s[1..]` drops the first element) |
| a precondition for this call could not be proved (+ related locations: the `requires`, and the part of the predicate that fails) | a lemma is called where its `requires` is not known | guard the call by the case where the `requires` holds (`\|ns\| > 1`), or pass arguments that satisfy it |
| value does not satisfy the subset constraints of 'nat' | an argument `fuel - 1` or `n - 2` passed as a `nat` may be negative | guard the call: `if fuel > 0`, `if n >= 2` |
| lower bound out of range | a slice `s[1..]` where `\|s\| >= 1` is not known | guard by `\|s\| > 0` |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure (the parameters in order) | `decreases` on what shrinks, as `Resolve` has (`decreases fuel, \|p\|`) |

---

## Part 1 · `LoopIsELOOP`

Statement: on `Loop` (a root holding `/a -> /b` and `/b -> /a`), resolving `/a` gives `ELOOP`
at every fuel. By hand: at fuel 0 the link `/a` cannot be expanded, so `ELOOP`. At fuel 1, `/a`
expands to `/b` with fuel 0, and `/b` cannot be expanded. At fuel `n >= 2`, two expansions bring
the walk back to `/a` with fuel `n - 2`. So the proof is an induction with a step of 2, plus one
assert that the path the round trip rebuilds is the path `["a"]` it started from.

### Induction with a step of 2

**R1 · a recursive lemma call on `n - 2`, `if n >= 2 { L(n - 2); }`,** changes the **context**:
the lemma's own `ensures` at `n - 2`, the induction hypothesis, becomes known. A step of 2 fits a
property that repeats every two steps. The hypothesis at `n - 1` is about a different case (here
an odd number, where the lemma says nothing: the probe's `requires` fails). `{:induction false}`
turns off Dafny's automatic induction, so the hypothesis is known only through this call. The
guard keeps `n - 2` a `nat`, and the small cases (`n == 0`) need no call. The verifier unfolds
`Ferry` two levels by itself, so `Ferry(n) == Ferry(n - 2)` needs no step (the first probe).
Placeholders: `Ferry(n)`, the shore of a ferry after `n` crossings, which flips at every crossing.

| Experiment | Verifier |
|---|---|
| probe `assert Ferry(n) == Ferry(n - 2);` | ✓ known |
| probe `R1_even(n - 1);` | ✗ precondition `requires n % 2 == 0` |
| off R1 `R1_even(n - 2);` | ✗ postcondition `ensures Ferry(n) == West` |

In the exercise the cycle is `/a -> /b -> /a`, two expansions, so the step is 2. A call on
`fuel - 1` is legal but useless: it is about `/a` at `fuel - 1`, while one expansion from `/a`
reaches `/b`.

### A sequence identity for a rebuilt argument

**R2 · a sequence-identity assert `assert s[1..] + [x] == t;`** changes the **context**: an
equation between two sequences becomes known. `Turns` rebuilds its first argument at every step
(`q[1..] + [q[0]]`). The verifier unfolds `Turns` two levels by itself: it reaches `Turns` at
`n - 2` on the queue as rebuilt (the first probe). So the number of unfoldings is not what is
missing. What is missing is that this rebuilt queue *is* `["ed", "vi"]` (the second probe):
two sequences are proved equal only when an `==` between them is asked for. The assert asks,
for the queue the **last** step builds; afterwards the two calls have equal arguments. The
identity for the first slice (`["ed", "vi"][1..] + ["ed"] == ["vi", "ed"]`) does not help: the
verifier already handles that one. Placeholders: a round-robin ready queue `q` of process
names, and `Turns(q, n)`, the queue after `n` time slices (the front process runs, then goes to
the back).

| Experiment | Verifier |
|---|---|
| probe `assert Turns(["ed", "vi"], n) == Turns(["vi", "ed"][1..] + ["vi"], n - 2);` | ✓ known |
| probe `assert Turns(["ed", "vi"], n) == Turns(["ed", "vi"], n - 2);` | ✗ unknown |
| off R2 `assert ["vi", "ed"][1..] + ["vi"] == ["ed", "vi"];` | ✗ postcondition `ensures Turns(["ed", "vi"], n) == Turns(["ed", "vi"], n - 2)` |

In the exercise each expansion rebuilds the path as `target + rest`. Two expansions from `/a`
give the target of `/b` followed by what is left of the path `/b`, which is nothing. The
verifier reaches `Resolve` at `fuel - 2` on that rebuilt path by itself, but it does not see
that the path is `["a"]`, the path the hypothesis is about. The identity has the shape
`[t] + [n][1..] == [t]`, for the path the second expansion builds. The identity for the first
expansion does not help, as in R2. An equation between two calls of `Resolve` on the way round
also works, because proving it makes the verifier compare the paths. The identity says what is
actually missing.

### Worked combination

**W1 · R1 + R2:** after an even number of slices the queue is as it started, and after an odd
number it is swapped. The cycle has length 2, so the induction steps by 2 (R1). One identity for
the queue the second slice builds lets the hypothesis at `n - 2` apply (R2). The base cases
`n == 0` and `n == 1` need no step. The exercise differs: its conclusion is one value at every
fuel, and its rebuilt argument is a path, `target + rest`.

| Experiment | Verifier |
|---|---|
| off W1 `assert ["vi", "ed"][1..] + ["vi"] == ["ed", "vi"];` | ✗ postcondition `ensures Turns(["ed", "vi"], n) == (if n % 2 == 0 then ["ed", "vi"] else ["vi", "ed"])` |
| off W1 `W1_swap(n - 2);` | ✗ postcondition `ensures Turns(["ed", "vi"], n) == (if n % 2 == 0 then ["ed", "vi"] else ["vi", "ed"])` |

## Part 2 · `ChainBudget`

Statement: if `IsChain(fs, ns, f)`, resolving `/ns[0]` gives `Found(f)` when `fuel >= |ns| - 1`
and `ELOOP` otherwise. `IsChain` is recursive: with one name, `/ns[0]` is an entry for the file
`f`; with more, `/ns[0]` is a symlink with target `[ns[1]]` and `IsChain(fs, ns[1..], f)` holds. A
chain of `|ns|` names has `|ns| - 1` links, and each costs one unit of fuel. The chain may be
acyclic and still too long: the budget, not a cycle, is what gives `ELOOP`.

### Induction where two arguments shrink

**R3 · an induction call `L(s[1..], t - 1)` on two shrinking arguments** changes the **context**:
the hypothesis at the shorter sequence and the smaller budget. When one step of the function uses
up one element and one unit of budget, the threshold in the `ensures` (`t >= |s|`) holds for
`(s, t)` exactly when it holds for `(s[1..], t - 1)`, so the hypothesis is the same statement one
step on. The guard is the case where the function takes that step (`|q| > 0 && t > 0`); in the
other cases it stops, and the `ensures` follows by one unfolding. The guard also keeps the call
legal: without `|q| > 0` the slice gives "lower bound out of range", and without `t > 0`,
`t - 1` gives "value does not satisfy the subset constraints of 'nat'" (the two probes). Without
`{:induction false}` Dafny proves this lemma by itself. Placeholders: a printer queue `q` and
`Left(q, t)`, the jobs still queued after `t` ticks, one job printed per tick.

| Experiment | Verifier |
|---|---|
| probe `if t > 0 { R3_drain(q[1..], t - 1); }` | ✗ other: lower bound out of range, on the slice q[1..] |
| probe `if \|q\| > 0 { R3_drain(q[1..], t - 1); }` | ✗ other: value does not satisfy the subset constraints of 'nat', on t - 1 |
| off R3 `if \|q\| > 0 && t > 0 { R3_drain(q[1..], t - 1); }` | ✗ postcondition `ensures \|Left(q, t)\| == (if t >= \|q\| then 0 else \|q\| - t)` |

In the exercise the step is one expansion: from `ns` to `ns[1..]` and from `fuel` to
`fuel - 1`. The hypothesis needs `IsChain(fs, ns[1..], f)`, which the verifier gets by unfolding
`IsChain(fs, ns, f)` once when `|ns| > 1`. When `ns` has one name, the call's `requires` fails
("a precondition for this call could not be proved", pointing at `|ns| >= 1` in `IsChain`).

## Part 3 · `ChainNeedsBudget`

Statement: on `Chain` (a root holding `/a -> /b -> /c -> /f`, with `/f` the file 4), resolving
`/a` gives `Found(4)` at fuel 3 or more and `ELOOP` below; at `MAXSYMLINKS` it resolves.

### One lemma call per value

**R4 · a call of a general lemma, `L(q, 10);`,** changes the **context**: its `ensures` becomes
known at those arguments only. A conclusion at `t` and another at `10` need two calls (one step
each); before them neither is known (the first probe). On literal arguments the verifier computes
a recursive function by itself (the last probe), so a `requires` such as `IsChain` on a literal
instance needs no step; on a symbolic `q` it computes nothing. Placeholders: `R3_drain` as the
general lemma, a queue `q` with three jobs.

| Experiment | Verifier |
|---|---|
| probe `assert \|Left(q, 10)\| == 0;` | ✗ unknown |
| off R4 `R3_drain(q, t);` | ✗ postcondition `ensures \|Left(q, t)\| == (if t >= 3 then 0 else 3 - t)` |
| off R4 `R3_drain(q, 10);` | ✗ postcondition `ensures \|Left(q, 10)\| == 0` |
| probe `assert Left(["lp", "scan"], 1) == ["scan"];` | ✓ known |

In the exercise `ChainBudget` is the general lemma, `["a", "b", "c", "f"]` and `4` are the chain
of `Chain`, and the two `ensures` speak about `fuel` and about `MAXSYMLINKS`.

## Traps

- **`{:induction false}`.** `LoopIsELOOP` and `ChainBudget` carry it, so the induction hypothesis
  exists only where you call the lemma yourself. Without it, Dafny's automatic induction supplies
  hypotheses on its own: with an equation between two calls of `Resolve` as the extra assert,
  `LoopIsELOOP` would then verify with no recursive call at all. With it, the recursive call is
  required, and the induction is yours. (The empty stubs fail either way.)
- **A step of 1 around a cycle of 2.** In `LoopIsELOOP`, calling the lemma on `fuel - 1` verifies
  as a call but proves nothing useful: "a postcondition could not be proved on this return path".
  The hypothesis must be at the point where the walk is back at `/a`.
- **The rebuilt path.** The recursive call on `fuel - 2` alone fails with the same postcondition
  error. The verifier does reach `Resolve` at `fuel - 2` after two expansions, but on the path as
  rebuilt (`target + rest`), and it does not see that this path is `["a"]`. One sequence identity
  for the path the second expansion builds fixes it (R2). The identity for the first expansion
  (`/a` rebuilds into `["b"]`) is true but does not help: the same error. An equation between two
  calls of `Resolve` on the way round also works.
- **Guards keep calls legal.** Without `if fuel >= 2` (or `fuel > 0`), `fuel - 2` (or `fuel - 1`)
  gives "value does not satisfy the subset constraints of 'nat'". Without `|ns| > 1`, the call on
  `ns[1..]` gives "a precondition for this call could not be proved".
- **The threshold moves with the call.** In `ChainBudget`, recursing on `fuel` instead of
  `fuel - 1` gives a hypothesis with the threshold `fuel >= |ns| - 2`, which is not the goal's:
  the postcondition error at the `if`.
- **One call, one value.** `ChainBudget(Chain, …, fuel)` says nothing about `MAXSYMLINKS`, even
  though `fuel` is arbitrary: call it again at `MAXSYMLINKS`.
- **Literal instances are computed.** `IsChain(Chain, ["a", "b", "c", "f"], 4)` needs no proof,
  and neither do small cases such as `Resolve(Chain, ROOT, ["a"], 2) == ELOOP`. A list that is not
  a chain of `Chain` (stopping at `/c`) fails the `requires` of `ChainBudget`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction around a cycle of length k | `if n >= k { L(n - k); }` in a `{:induction false}` lemma | R1 |
| make the verifier see that a rebuilt argument is a literal | `assert [t] + [n][1..] == [t];` or `assert s[1..] + [x] == t;`, for the argument the last step builds | R2 |
| induction along a sequence that also uses up a budget | `if \|s\| > 0 && t > 0 { L(s[1..], t - 1); }` | R3 |
| the `requires` of the recursive call from a recursive predicate | nothing: `P(s)` unfolds one level to `P(s[1..])` by itself | R3 |
| a general lemma's conclusion at a value | `L(args);` once per value an `ensures` mentions | R4 |
| a `requires` on literal arguments | nothing: the verifier computes it | R4 |
| keep `n - k` a `nat` in a call | guard `if n >= k` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
