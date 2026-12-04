# H104 · RESOLVE_IN_ROOT with symlinks: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `while` loops with invariants, sequences with `+` and
slices, maps (`k in m`, `m[k]`), datatypes with `match` and discriminators (`n.Link?`), ghost
functions; the path model and the done + remaining invariant of M172; induction by a recursive
lemma call under `{:induction false}`, generalized to an arbitrary start, and the chroot jail of
M173. **New here:** a spec function that terminates by a **pair** `decreases fuel, |pending|`
(a symlink hop makes the work list longer and costs fuel), the same pair as the measure of a
loop and of an induction, a done + remaining invariant that carries the budget and an early
`return`, and an induction over two budgets that step down together (fuel monotonicity).

**Modeling (topic 15):** a directory is the list of names from the real root, `[]` being the real
root. A `Seg` is `Dot` (stay), `Up` (`".."`) or `Name(n)` (enter the child `n`). `Step(cur, s)`
does one `Seg` (at `[]`, `Up` stays at `[]`); `JailStep(root, cur, s)` is `Step` except that `Up`
at `root` stays at `root`; `Jail(root, cur, p)` does all of `p` with `JailStep`, first `Seg`
first (M173). The file tree `fs: map<seq<string>, Node>` maps full paths to `Dir`, `File` or
`Link(target, absolute)`, a symlink whose `target` is already a `seq<Seg>`. Directories are not
required to exist: a `Name` that is not a link is entered whatever it is (no ENOENT, no ENOTDIR).
`InRoot(fs, root, cur, pending, fuel)` is Linux openat2 `RESOLVE_IN_ROOT` on that model. It
does the `Seg`s of `pending` from `cur`, front to back, and returns `Ok(path)` or `ELOOP`:

| next `Seg` | `InRoot` continues with |
|---|---|
| none left | the result `Ok(cur)` |
| `Name(n)`, `cur + [n]` a `Link` `l`, `fuel == 0` | the result `ELOOP` (too many links) |
| `Name(n)`, `cur + [n]` a `Link` `l`, `fuel > 0` | directory `root` if `l.absolute`, else `cur` (the link's own directory); pending `l.target + rest`; `fuel - 1` |
| anything else | directory `JailStep(root, cur, s)`; pending `rest`; the same `fuel` |

`MAXSYMLINKS = 40` is the Linux limit. On sequences `s <= t` says `s` is a prefix of `t`, so
`root <= path` says the path lies under `root`. `NoLinks(fs)` says no node of `fs` is a `Link`.
Left out on purpose: mount points, magic links (`/proc/self/fd`), concurrent renames during the
walk (the `".."` race), and permission checks.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H104` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that return (the opening `{` stands for a path that runs off the end; else a `return`, or the branch it points to such as `} else {`) the context does not imply that `ensures` | the loop invariant (R2), the recursive call of that branch (R3, R5), or the general lemma's call (R4) |
| this invariant could not be proved to be maintained by the loop | one pass of the body does not do what the spec function does in that case | compare the case with the spec function's: order of `target + rest`, the restart directory, the clamp at root |
| cannot prove termination; try supplying a decreases clause for the loop | the loop's guessed measure (from the guard) does not go down: a link hop makes the work list longer | `decreases fuel, \|pending\|` (R1) |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call is not smaller under the default measure (the parameters in order) | the spec function's own `decreases` on the lemma (R3) |
| upper bound below lower bound or above length of sequence | the slice `cur[..\|cur\| - 1]` is not known to be in range | an invariant that keeps the current directory under `root`, plus the test that it is not `root` (together they give a nonempty `cur`); or test `\|cur\| > 0` too, and get the second ensures from `InRootContained` after the loop |
| a precondition for this call could not be proved | a lemma call where its `requires` does not hold | call the general lemma at a start that meets its `requires` (R4) |
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point | a path through the method that never sets `r` | `r := Ok(cur);` after the loop |

---

## Part 1 · `ResolveInRoot`

Statement: for every tree `fs`, jail directory `root` and path `p`, the method returns exactly
`InRoot(fs, root, root, p, MAXSYMLINKS)`, and when that is `Ok(path)`, `root <= path`. The spec
functions are ghost, so the code looks at `fs` and `pending[0]` itself.

### A loop on a budget

**R1 · `decreases fuel, |w|` on a `while` loop** changes the **goal list**. Each pass must make the
pair smaller in lexicographic order: `fuel` goes down (and `|w|` may then grow), or `fuel` stays
and `w` gets shorter. Without it Dafny guesses `|w|` from the guard `|w| > 0`, and a split pass
makes `w` longer, so the loop is not known to terminate. Placeholders: `ws: seq<int>`,
`fuel0: nat`, and `Split` (the guide's spec function: a positive item `k` becomes two copies of
`k - 1` in front of the rest for one unit of fuel, any other item adds 1 to the count).

| Experiment | Verifier |
|---|---|
| off R1 `decreases fuel, \|w\|` | ✗ termination `while \|w\| > 0` |

**R2 · the invariant `Split(w, n, fuel) == Split(ws, 0, fuel0)`** changes the **goal list**: it is
M172's done + remaining form, with the budget as one more piece of state. Finishing from the
current state `(w, n, fuel)` gives the answer for the whole input, and one pass does what one
unfolding of `Split` does. The early `return Spin;` is not checked against the invariant but
against the `ensures`; there the invariant, unfolded once, says the run from here is `Spin` (the
probe). Placeholders: as R1, and `Out = Done(v) | Spin`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant Split(w, n, fuel) == Split(ws, 0, fuel0)` | ✗ postcondition `ensures r == Split(ws, 0, fuel0)` · ✗ postcondition `return Spin;` |
| probe `assert Split(w, n, fuel) == Spin;` | ✓ known |

The exercise's loop is R2 with `InRoot` for `Split`: the state is `(cur, pending, fuel)`, a link
hop puts the target in front of the rest (as a split puts the two copies in front), and the
early return gives `ELOOP`. It needs one more invariant, the current directory stays under
`root`, for the second ensures.

## Part 2 · `InRootContained`

Statement: for every `fuel`, if `InRoot` from `root` succeeds, `root` is a prefix of its path: no
`".."` and no symlink, absolute or relative, takes the walk out of the jail.

### Induction on a budget

**R3 · `decreases fuel, |w|` on a lemma** changes the **goal list**. Each recursive call (an
induction hypothesis, M173's R1) must be at a smaller pair. A lemma that recurses where a spec
function recurses takes that function's own measure. Without it Dafny uses the default measure,
the parameters in order, and the call on the split list `[w[0] - 1, w[0] - 1] + w[1..]` is not
smaller (it is not a slice of `w`). The body has one branch per case of `Split`, each calling
the lemma where `Split` continues. When the budget is out in the split case, `Split` is `Spin`,
not `Done`, so that branch has nothing to prove. Placeholders: `w: seq<int>`, `acc: int` with
`acc >= 0`, `fuel: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases fuel, \|w\|` | ✗ termination `R3_nonneg([w[0] - 1, w[0] - 1] + w[1..], acc, fuel - 1);` |

**R4 · calling the general lemma at the fixed start** changes the **context**, as M173's R2. A
lemma about the run from `acc = 0` alone cannot recurse on itself: one item later the run is at
`acc = 1` (the probes). Prove the claim for every start that meets a `requires` (R3), then call
it at the fixed start. The general lemma's `requires` is a goal at the call: `0` meets it, and
the probe at `-1` does not. Placeholders: `ws: seq<int>`, `fuel: nat`.

| Experiment | Verifier |
|---|---|
| off R4 `R3_nonneg(ws, 0, fuel);` | ✗ postcondition `ensures Split(ws, 0, fuel).Done? ==> Split(ws, 0, fuel).v >= 0` |
| probe `R3_nonneg(ws, -1, fuel);` | ✗ precondition `R3_nonneg(ws, -1, fuel);` |
| probe `assert Split(ws, 0, fuel) == Split(ws[1..], 0, fuel);` | ✗ unknown |
| probe `assert Split(ws, 0, fuel) == Split(ws[1..], 1, fuel);` | ✓ known |

In the exercise the general start is any `cur` with `root <= cur`. That `requires` is the
invariant the walk keeps, the same one as the loop's second invariant. At every call the
verifier proves it for the new directory by itself: `root` for an absolute link, `cur` for a
relative one, `cur + [n]`, and the parent of a `cur` that is not `root`.

## Part 3 · `FuelMono`

Statement: if `InRoot` from `cur` succeeds with budget `f`, it gives the same result with any
budget `g >= f`. A successful resolution never depends on how close it came to `ELOOP`. The
lemma is frozen with `{:induction false}`, so your calls are its only induction hypotheses. Its
`decreases` goes between `// END SPEC` and the body.

**R5 · the induction call `R5_mono(…, f - 1, g - 1);` in the costly case** changes the
**context**. Two budgets `f <= g` pay for the same split, so the hypothesis compares the two runs
one split later, at `f - 1 <= g - 1`. In that branch `f > 0` is known (the probe): the `f`-run is
`Done`, so it did not stop with `Spin`. Hence `g > 0` too, and both subtractions are `nat`s. In
the other branch the call keeps both budgets. Placeholders: `w: seq<int>`, `acc: int`,
`f g: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert f > 0;` | ✓ known |
| off R5 `R5_mono([w[0] - 1, w[0] - 1] + w[1..], acc, f - 1, g - 1);` | ✗ postcondition `ensures Split(w, acc, g) == Split(w, acc, f)` |

The exercise's `FuelMono` is R5 with `InRoot` for `Split`. The costly case is a `Name` whose
path is a `Link`, and the call there also carries the link's restart directory.

## Part 4 · `NoLinksIsJail`

Statement: if no node of `fs` is a link, `InRoot` from `root` succeeds for every budget and gives
M173's chroot `Jail(root, root, p)`. Without symlinks, `RESOLVE_IN_ROOT` is a chroot.

### Worked combinations

**W1 · R3 + R4 under a hypothesis about every item:** with no positive item, nothing is ever
split, so `Split(ws, 0, fuel)` is `Done(|ws|)` whatever the budget. Generalize the start (R4) to
any `acc` and prove that by induction (R3). Here `|w|` alone goes down, since the budget is never
spent. Then call it at `0`. The `requires` over all items is used at `w[0]` by itself (the probe)
and holds for `w[1..]` at the call with no step.

| Experiment | Verifier |
|---|---|
| probe `assert w[0] <= 0;` | ✓ known |
| off W1 `W1_gen(w[1..], acc + 1, fuel);` | ✗ postcondition `ensures Split(w, acc, fuel) == Done(acc + \|w\|)` |
| off W1 `W1_gen(ws, 0, fuel);` | ✗ postcondition `ensures Split(ws, 0, fuel) == Done(\|ws\|)` |

The exercise is W1 with `InRoot` for `Split` and `Jail(root, cur, p)` for `acc + |w|`. The
hypothesis `NoLinks(fs)` is about every node of the map, not every item of the list, and it is
used at the looked-up path `cur + [n]` in the same way.

## Traps

- **The loop needs the pair as its measure.** Without `decreases fuel, |pending|`: "cannot prove
  termination; try supplying a decreases clause for the loop". Dafny's guess `|pending|` fails
  at the link hop, where `pending` grows.
- **The target appended after the rest.** Putting it after the rest, or not restarting at
  `root` for an absolute link, gives "this invariant could not be proved to be maintained by the
  loop" on the done + remaining invariant: the pass no longer does what `InRoot` does.
- **`".."` that climbs past root.** Going to the parent whenever `cur` is not empty (the plain
  `Step`) breaks both invariants. With the root test but no invariant keeping `cur` under
  `root`, the second ensures fails, and so does the slice `cur[..|cur| - 1]`: `cur != root`
  alone does not make `cur` nonempty.
- **Spending fuel that is not there.** `InRoot` returns `ELOOP` at a link with no budget left;
  without that test, `fuel := fuel - 1` gives "value does not satisfy the subset constraints of
  'nat'", and entering the link as a plain name when `fuel == 0` gives "this invariant could
  not be proved to be maintained by the loop" on the done + remaining invariant.
- **The spec functions are ghost.** Code cannot call `JailStep` or `InRoot`. It tests
  `q in fs && fs[q].Link?` and `cur != root` itself.
- **Induction on a lemma fixed at root fails.** After one `Seg`, or a relative link, the walk is
  no longer at `root`, so a call of `InRootContained` or `NoLinksIsJail` on the rest is about the
  wrong start. Prove the milestone for any `cur` first (R4).
- **A lemma that recurses where `InRoot` does needs `InRoot`'s measure.** Without it: "cannot
  prove termination; try supplying a decreases clause" at both calls (the default measure fails
  at the link hop and at a `Name`). `NoLinksFrom` never takes the link case, so `decreases |p|` is
  enough there.
- **The general containment lemma needs `requires root <= cur`.** From a `cur` above `root`
  the claim is false, and the postcondition error appears at its outer `if`.
- **Lowering only one budget at a link.** In `FuelMono`, a call with `f - 1, g` gives a
  hypothesis about the wrong pair of runs: the postcondition error at the link test.
- **Automatic induction can hide the calls.** Without `{:induction false}` Dafny proves the two
  milestones by itself once their `decreases` is written, and `FuelMono` too, which is why
  `FuelMono` carries the attribute in the frozen spec. A helper lemma that restates `FuelMono`
  without the attribute, or a milestone stripped of it, passes the checker the same way. Keep
  the attribute and write the calls: they are the induction.
- **A compiled copy of `InRoot` is not the loop.** A non-ghost recursive function with
  `InRoot`'s body (or a recursive method), plus a lemma that it equals `InRoot`, also passes the
  checker and needs no invariant at all. The exercise is the loop and its invariants (R1, R2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop whose work list can grow while a budget shrinks | `while \|w\| > 0 decreases fuel, \|w\|` | R1 |
| a loop that computes a budgeted recursive spec function | `invariant F(state, rest, fuel) == F(init, input, fuel0)` | R2 |
| the result when the budget runs out inside the loop | `return` the failure value; the invariant gives the `ensures` | R2 |
| an induction that follows a function with `decreases a, b` | the same `decreases a, b` on the lemma, one branch per case of the function | R3 |
| a fact about a run from a fixed start | a general lemma for every start that meets a `requires`, called at the fixed start | R4 |
| a run with a bigger budget gives the same success | induction; at the costly step, call with both budgets minus one | R5 |
| a hypothesis about every key of a map, used at a lookup | nothing: `forall q :: q in fs ==> …` fires at the `fs[q]` the function unfolds to | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
