# H143 · realpath: resolve and canonicalize through inodes: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
sequences with `+` and slices, maps (`k in m`, `m[k]`), datatypes with `match` and discriminators
(`fs[c].Dir?`), ghost functions, `return` inside a loop; the "what is left gives the same answer"
invariant of M248; induction by a recursive lemma call under `{:induction false}`, with a
`decreases` on the path (M249). **New here:** a loop whose measure is a **pair**
`decreases fuel, |rest|` (a symlink makes the work list longer and costs fuel), the "what is left"
invariant with a budget, a method with two out-parameters (`return ENOENT, q;`), a **name stack**
kept canonical by an invariant, a snoc lemma for a function that peels the front, splitting a
sequence at its last element, and lemmas that use a well-formedness predicate.

**The model.** `type Ino = nat` (an inode number), `type Name = string` (one path component),
`const ROOT: Ino := 0` (the root directory), `const MAXSYMLINKS: nat := 40` (the Linux limit on
symlink expansions). `datatype Option<T> = None | Some(v: T)` is the file's own (no standard
library). An inode is `Dir(entries, parent)` (`entries: map<Name, Ino>` names the children,
`parent` is the directory above), `File(size)`, or `Symlink(target, absolute)`, whose `target` is a
path, `absolute` saying whether it starts with `/`. The file system is `FS = map<Ino, Inode>`. A
path is a `seq<Name>` already split on `/`. `Lookup(fs, d, n)` is one directory lookup (compiled).
`WF(fs)` says: `ROOT` is a directory and its own parent; no entry names `ROOT`; a directory `c`
named by an entry of `d` has `fs[c].parent == d`. The results are `Found(ino)`, `ENOENT`,
`ENOTDIR` and `ELOOP`. `Resolve(fs, cur, p, fuel)` (ghost) does the names of `p` from `cur`,
front to back:

| next name `p[0]` (with `cur` a directory of `fs`) | `Resolve` continues with |
|---|---|
| none left | the result `Found(cur)` |
| (`cur` not in `fs` / not a directory) | the result `ENOENT` / `ENOTDIR` |
| `"."` | `cur`, the rest, the same fuel |
| `".."` | `fs[cur].parent`, the rest, the same fuel |
| a name missing from `cur`, or naming an inode not in `fs` | the result `ENOENT` |
| a symlink, `fuel == 0` | the result `ELOOP` |
| a symlink, `fuel > 0` | `ROOT` if the link is absolute, else `cur` (the link's own directory); the target in front of the rest; `fuel - 1` |
| any other entry `c` | `c`, the rest, the same fuel |

`PlainWalk(fs, cur, q)` (ghost) follows `q` with `Lookup` alone and gives `None` at any `"."`,
`".."` or symlink: a path it accepts is **canonical**. `Realpath` must return `Resolve` from
`ROOT` with `MAXSYMLINKS` and, on `Found(i)`, a canonical `q` that `PlainWalk` takes from `ROOT`
to `i` (`[]` for `ROOT` itself). Left out on purpose: permissions, mount points, `O_NOFOLLOW` (the
last name is always followed), concurrency, and the empty symlink target (Linux answers `ENOENT`;
here a relative link with target `[]` names its own directory, an absolute one `ROOT`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H143` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end of the body) the known facts do not give the `ensures` | an invariant that carries the fact out of the loop (R2), or a missing step of an induction (R3, R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a lemma call before the update (W1, W2), or a case that must `return` |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guessed no measure for the loop, or its guess fails | `decreases fuel, \|rest\|` (R1) |
| decreases expression might not decrease | the written loop measure does not go down on some pass | a pair whose first part goes down where the second grows (R1) |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call changes an earlier parameter, so the default measure fails | `decreases \|q\|` on the lemma (R3) |
| a precondition for this call could not be proved | a lemma's `requires` is not known at the call | the invariant or guard that supplies it (`cur != ROOT` before `PopParent`) |
| decreases expression at index 0 must be bounded below by 0 | the first part of a lemma's measure is an `int` that may be negative at the call (here the default measure, which starts with `t`) | write the measure that really goes down: `decreases \|cs\|` (R3) |
| element might not be in domain | a map lookup `fs[cur]` where `cur in fs` is not known | test it first, and `return ENOENT, q;` when it fails |
| upper bound below lower bound or above length of sequence | a slice such as `q[..\|q\| - 1]` where `\|q\| > 0` is not known | the stack invariant and `PopParent`, whose ensures gives `\|q\| > 0` |
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point | some path ends without assigning an out-parameter | assign both `r` and `q` on every path |
| Verification out of resource | the verifier gave up, often because a needed lemma call is missing | the missing call (`PlainSnoc` in `PopParent`) |
| a call to a ghost function is allowed only in specification contexts | code calls `Resolve` or `PlainWalk` (rejected before verification) | test `fs` in code; keep the ghost functions in invariants |

---

## Part 1 · `Realpath` (milestones `PlainSnoc`, `PopParent`, `AtRoot`)

Statement: one `while` loop, no recursion, over the state `(cur, rest, fuel, q)`: the directory
reached, the names still to do, the budget, and the name stack. It does what `Resolve` does, case
by case, so `r` is `Resolve(fs, ROOT, p, MAXSYMLINKS)`. The stack `q` is the canonical path to
`cur`: a plain entry pushes its name, `".."` pops one (except at `ROOT`), an absolute symlink
empties it, `"."` and a relative symlink leave it alone. The three milestones are the facts that
keep "`PlainWalk` takes `q` from `ROOT` to `cur`" true across a push, a pop, and at the end.

### A loop on a budget

**R1 · `decreases a, b` on a loop** changes the **goal list**: every pass must lower the pair
lexicographically, so either `a` goes down (and `b` may grow, by any amount), or `a` stays and
`b` goes down. Dafny guesses a measure for a loop from a comparison guard (`left > 0` gives
`left`); a pass that makes `left` larger breaks the guess. In the exercise a symlink makes `rest`
longer (the target goes in front) and costs one fuel, so the pair is `fuel, |rest|`, the same as
`Resolve`'s own `decreases`. Placeholders: the spooler's `left` pages and `r` retries.

| Experiment | Verifier |
|---|---|
| off R1 `decreases r, left` | ✗ termination `while left > 0` |

**R2 · "what is left" with a budget, `invariant Spool(left, r) == Spool(pages, retries)`**
changes the **goal list**. A ghost function that ends in a tail call, like `Resolve`, is a loop
in disguise: the loop's state is the arguments of one call part-way through, and that call has
the answer of the whole run. The budget is one more argument. Each pass does one unfolding of the
function (the verifier unfolds it by itself), and where the function stops with an answer the
loop returns that answer at once. After the loop the guard is false, and the function's base case
is the answer. Placeholders: `Spool`, `left`, `r`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant Spool(left, r) == Spool(pages, retries)` | ✗ postcondition `ensures o == Spool(pages, retries)` |

### A stack and its snoc lemma

**R3 · a snoc lemma for a front-peeling function**, `F(t, cs + [c]) == …F(t, cs)…`, by induction
on `cs`. `F` peels the **front**, so the induction does too: for a nonempty `cs`, `F(t, cs + [c])`
unfolds to `F(t + cs[0], (cs + [c])[1..])`, and the induction hypothesis is about
`cs[1..] + [c]`. Three steps: `decreases |cs|`, since the call changes the earlier parameter `t`
and the default measure (the parameters in order) fails; `assert (cs + [c])[1..] == cs[1..] + [c];`,
which links the two sequences; and the recursive call. The first element `(cs + [c])[0] == cs[0]`
needs no assert (the probe). Without the `decreases` there are two termination errors at the
call: the default measure starts with `t`, which changes, and `t` is an `int` that may be
negative ("decreases expression at index 0 must be bounded below by 0"). In the exercise, `PlainSnoc` is this lemma for `PlainWalk`, whose
first step also needs R5. Placeholders: `Temp(t, cs)`, `c`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases \|cs\|` | ✗ termination `R3_snoc(t + cs[0], cs[1..], c);` · ✗ termination `R3_snoc(t + cs[0], cs[1..], c);` |
| probe `assert (cs + [c])[0] == cs[0];` | ✓ known |
| off R3 `assert (cs + [c])[1..] == cs[1..] + [c];` | ✗ postcondition `ensures Temp(t, cs + [c]) == Temp(t, cs) + c` |
| off R3 `R3_snoc(t + cs[0], cs[1..], c);` | ✗ postcondition `ensures Temp(t, cs + [c]) == Temp(t, cs) + c` |

**R4 · splitting at the last element, `assert s[..k] + [s[k]] == s;`** changes the **context**.
A snoc lemma speaks about a sequence written `u + [x]`; to use it on a given `s`, call it on
`s[..k]` and `s[k]` (with `k := |s| - 1`) and make the verifier see that `s` is that
concatenation, by extensionality. Without the assert the lemma's ensures is about a different
term. In the exercise, `PopParent` and `AtRoot` both start this way: the last lookup of a
canonical path to `c` found `c`, so WF's parent clause names the directory before it, and WF's
"no entry names `ROOT`" says that a nonempty path never ends at `ROOT`. Placeholders: `s`, `k`.

| Experiment | Verifier |
|---|---|
| off R4 `assert s[..k] + [s[k]] == s;` | ✗ postcondition `ensures Temp(t, s) == Temp(t, s[..\|s\| - 1]) + s[\|s\| - 1]` |
| off R4 `R3_snoc(t, s[..k], s[k]);` | ✗ postcondition `ensures Temp(t, s) == Temp(t, s[..\|s\| - 1]) + s[\|s\| - 1]` |

**R5 · `match F(x) { case Off => … case At(u) => … }` in a lemma** changes the **context**: in
the `At(u)` case the verifier knows `F(x) == At(u)`, with `u` naming the value inside. That is
the state the function's own recursion moves to, so the recursive call starts from `u`. Before
the match nothing is known about which case `Step` takes, so `Clamp(t, cs)` cannot be unfolded
to a call at `t + cs[0]` (the first probe fails: the command may switch the thermostat `Off`);
inside `At(u)` it unfolds to `Clamp(u, cs[1..])` (the second probe). In `PlainSnoc` the match is
on `Lookup(fs, cur, q[0])`, and the call starts from the `c` it found. Placeholders: `Step`,
`Clamp`, `u`.

| Experiment | Verifier |
|---|---|
| probe `assert Clamp(t, cs) == Clamp(t + cs[0], cs[1..]);` | ✗ unknown |
| probe `assert u == t + cs[0];` | ✓ known |
| probe `assert Clamp(t, cs) == Clamp(u, cs[1..]);` | ✓ known |
| off R5 `R5_match(u, cs[1..]);` | ✗ postcondition `ensures Clamp(t, cs).At? ==> Clamp(t, cs).deg == Temp(t, cs)` |

### Worked combinations

**W1 · R3 in a loop: push.** Replay commands into a log, keeping `t == Temp(t0, log)`. Before the
push `log := log + [cmds[i]]`, call the snoc lemma on the **old** log: a lemma call adds its
ensures at the arguments of that call, and after the update those arguments no longer have names.
In the exercise, a plain entry calls `PlainSnoc` at `ROOT`, `q` and `n`, then pushes.

| Experiment | Verifier |
|---|---|
| off W1 `invariant t == Temp(t0, log)` | ✗ postcondition `ensures log == cmds && t == Temp(t0, log)` |
| off W1 `R3_snoc(t0, log, cmds[i]);` | ✗ invariant maintained `invariant t == Temp(t0, log)` |

**W2 · R4 in a loop: pop.** Undo the last `n` commands, one per pass, from the end. Before the pop
`log := log[..|log| - 1]`, R4's lemma on the current log gives `Temp` of the shorter one. In the
exercise, `".."` calls `PopParent` on `q` and `cur` (when `cur != ROOT`), then pops.

| Experiment | Verifier |
|---|---|
| off W2 `R4_last(t0, log);` | ✗ invariant maintained `invariant t == Temp(t0, log)` |

The exercise puts these together: R1's measure and R2's invariant on `Resolve`, plus a second
invariant on the stack kept by W1's push and W2's pop.

## Traps

- **One `while` loop, no recursion.** A compiled recursive copy of `Resolve` that also returns a
  path (or a recursive helper method with the same `ensures`) verifies with no loop, and `./check`
  passes it: neither the spec nor the checker can forbid a helper. The GOAL's "one loop" is on
  you, as in a kernel's path walk.
- **`Resolve` and `PlainWalk` are ghost.** `r := Resolve(fs, ROOT, p, MAXSYMLINKS);` is rejected
  before verification ("a call to a ghost function is allowed only in specification contexts").
  Test `fs` in code.
- **Test in `Resolve`'s order, and guard every lookup.** `fs[cur]` needs `cur in fs`, `.entries`
  needs `fs[cur].Dir?`: without the test, "element might not be in domain" or "destructor
  'entries' can only be applied to datatype values constructed by 'Dir'".
- **An error case must `return`.** Falling through after a failed test (to the next pass) breaks
  the "what is left" invariant, since `Resolve` had already stopped there.
- **The measure is a pair.** `decreases |rest|` alone gives "decreases expression might not
  decrease" at the `while`: a symlink makes `rest` longer. With no `decreases`: "cannot prove
  termination; try supplying a decreases clause for the loop".
- **Call the lemma before the update.** `PlainSnoc(fs, ROOT, q, n)` and `PopParent(fs, q, cur)`
  talk about the old `q` and `cur`. After `q := q + [n]`, the old stack has no name left.
- **`".."` at `ROOT` does not pop.** `PopParent` needs `cur != ROOT` (a precondition error
  otherwise). At `ROOT` the parent is `ROOT`, so nothing changes, `q` included.
- **An absolute symlink empties the stack.** Restarting at `ROOT` with the old `q` breaks the stack
  invariant ("not maintained"): `PlainWalk` takes `q` to the old `cur`, not to `ROOT`.
- **`{:induction false}` on `PlainSnoc`.** Without it, Dafny's automatic induction supplies the
  induction hypothesis: the lemma then verifies with the `decreases` and the slice assert alone,
  with no recursive call, and the call teaches nothing. With an empty body it still fails. Keep
  the attribute and write the call (R3).
- **`PopParent` without its `PlainSnoc` call** gives no postcondition error but "Verification
  out of resource (PopParent)": the verifier keeps unfolding `PlainWalk` looking for the last
  step, which only the lemma gives it.
- **`AtRoot` is optional in one way.** Setting `q := []` when the loop ends at `ROOT` also meets
  the third `ensures`, since `PlainWalk(fs, ROOT, [])` is `Some(ROOT)`. `AtRoot` shows that
  the stack was already empty, which is what a real `realpath` relies on; it also lets you pop
  on "`q` is nonempty" instead of "`cur` is not `ROOT`".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop whose work list grows while a budget shrinks | `while \|rest\| > 0 decreases fuel, \|rest\|` | R1 |
| iterate a tail-recursive spec with a budget | `invariant Resolve(fs, cur, rest, fuel) == Resolve(fs, ROOT, p, MAXSYMLINKS)` | R2 |
| leave the loop with both outputs | `return ENOENT, q;` | R2 |
| keep a stack canonical | `invariant PlainWalk(fs, ROOT, q) == Some(cur)` | W1, W2 |
| push / pop | `q := q + [n];` / `q := q[..\|q\| - 1];` | W1, W2 |
| snoc lemma for a front-peeling function | `decreases \|q\|`; `assert (q + [n])[1..] == q[1..] + [n];`; recursive call | R3 |
| name the state a lookup moves to | `match Lookup(fs, cur, q[0]) { case None => case Some(c) => … }` | R5 |
| use a snoc lemma on a given sequence | `var k := \|q\| - 1; assert q[..k] + [q[k]] == q;` then the lemma at `q[..k]`, `q[k]` | R4 |
| a fact about the old stack | call the lemma before the update | W1, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
