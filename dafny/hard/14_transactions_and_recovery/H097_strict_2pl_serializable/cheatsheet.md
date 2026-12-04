# H097 · Strict 2PL orders conflicts by commit: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R6 has two:
`R6_choice` and `R6_guard`). Toggle its step and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and `match`, sequences and slices
`s[..n]`, maps, sets and set comprehensions, `exists`/`forall`, ghost predicates. From M165: the
lock table (`HeldMode`, `Valid`, `CompatibleReq`), forall statements with `ensures`, and mentioning
a term so a `forall` fact fires. From M166: induction by a recursive lemma call, and ranks along a
path. **New here:** facts about every prefix of a replayed history (induction on the prefix
length, from 0 or from a start position), proving an `exists` by contradiction, naming the
positions behind a member of a set comprehension, a ghost function that picks a witness, and
passing a ghost function as a lambda.

**Symbols.** `TxId`, `Key`: `nat` ids. `Op`: `LockS(t, k)`, `LockX(t, k)` (lock requests in mode
`S` or `X`), `Read(t, k)`, `Write(t, k, v)`, `Commit(t)`; every `Op` has `.t`, all but `Commit`
have `.k`. `h`: a history, `h[n]` runs at time `n`. `Locks(h[..n])`: the lock table after the
first `n` Ops. `Allowed(lt, e)`: `e` may run with table `lt`. `Valid2PL(h)`: every `h[n]` is
`Allowed` in `Locks(h[..n])`, and nothing of a transaction follows its `Commit`.
`Conflict(a, b)`: Reads or Writes of different transactions on one key, at least one a Write.
`PrecEdges(h)`: the edges `(h[i].t, h[j].t)` for conflicting `h[i]`, `h[j]` with `i < j`.
`Acyclic(E)`: no path of `E` (`IsPath`) ends where it starts. `RankedAcyclic(E, r)`: given; every
edge raising `r` rules out a cycle.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H097` checks that. To try a SKELETON
checkpoint, copy `solution.dfy` (or your own `problem.dfy`), edit the copy, and run
`tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path, what the verifier knows does not give that `ensures`. In an induction it often points at `if n > 0 {`: the path through the branch | the recursive call (R2), the extensionality step (R1), or the lemma call that closes the branch (R4) |
| the same, related location the `exists` of an `ensures`, at an `if forall … {` line | inside the contradiction branch, no contradiction was reached | call the lemmas whose facts clash (R4) |
| related location: this proposition could not be proved, at a `forall` inside a predicate | the predicate in the goal (`Acyclic`) unfolds to that `forall`, and it is the part not known | a lemma that gives the predicate (`RankedAcyclic`), or a forall statement |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for the arbitrary variables | mention the old terms (R3), or call the per-element lemma in the body (W2) |
| a precondition for this call could not be proved (+ related location: the `requires`) | the caller does not know the callee's `requires`, often a `forall` | a forall statement just before the call that proves it (W2) |
| assertion might not hold | the asserted fact is not known there | the step that supplies it |
| Verification out of resource (L), and "0 errors, 1 out of resource" | the verifier gave up on `L` within the resource limit, with no counterexample. It points at the name of `L`, not at a line. The `ensures` may be true but hard, or false: then the verifier sometimes searches without finding either a proof or a clean failure | first check that the statement is true on a small case by hand (see the `else 0` trap); then supply the step it lacks, as for a postcondition error |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var x :\| P(x)` where `exists x :: P(x)` is not known | guard it with `if exists x :: P(x)` (R6), or call the lemma that gives the witness first |

---

## Part 1 · `EdgeCommit`

The domain. Under **two-phase locking** a transaction takes a lock before each Read (`S` or `X`)
and each Write (`X`), and never acquires a lock after releasing one: a growing phase, then a
shrinking phase. Under **strict** 2PL the whole shrinking phase is at `Commit`: it keeps every lock,
`S` as well as `X`, until it commits, and `Commit` releases them all at once. (That is Ramakrishnan and Gehrke's strict 2PL;
Bernstein et al. and Weikum and Vossen call it rigorous or strong strict 2PL, and their strict 2PL
holds only `X` locks to commit. With `S` locks released early, a Read followed by another
transaction's Write need not be ordered by the reader's commit, and `EdgeCommit` is false.) The
model has no aborts. Two conflicting Ops need incompatible locks on the same key: one of them
is a Write, so one lock is `X`, and `X` excludes every other holder. So if `h[i]` comes first, its
transaction must have released its lock before `h[j]` could run, and only its `Commit` releases
locks: it committed in between. That is `EdgeCommit`. The proof has two facts about the lock table
after every prefix, both by induction on the prefix length: every table is `Valid`, and a lock that
a Read or Write needed is still held while its transaction has not committed. Then a proof by
contradiction puts them together.

Statement: `Valid2PL(h)`, `i < j < |h|` and `Conflict(h[i], h[j])` give a position `c` with
`i < c < j` and `h[c] == Commit(h[i].t)`. The milestones `LockValid` and `StillHeld` are the two
facts.

### Unfolding a replay at a prefix

**R1 · `assert s[..n][..n - 1] == s[..n - 1];`** changes the **context**. A replay function that
peels off the last element (`Run` in the guide, `Locks` in the exercise) unfolds at `s[..n]` to the
replay of `s[..n][..n - 1]`, the prefix of the prefix. That is `s[..n - 1]`, but the verifier does
not see it by itself. The assert makes it compare the two sequences element by element
(extensionality). Afterwards `Run(s[..n])` is `Do(Run(s[..n - 1]), s[n - 1])`. Placeholders:
`s: seq<Cmd>`, `0 < n <= |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Run(s[..n]) == Do(Run(s[..n][..n - 1]), s[n - 1]);` | ✓ known |
| off R1 `assert s[..n][..n - 1] == s[..n - 1];` | ✗ postcondition `ensures Run(s[..n]) == Do(Run(s[..n - 1]), s[n - 1])` |

The probe is the unfolding the verifier does by itself; R1 only renames its argument.

### Induction on the prefix length

**R2 · a recursive call `L(s, n - 1);`** changes the **context**: `L`'s `ensures` at the prefix one
shorter becomes known (the induction hypothesis). A fact about every prefix `s[..n]` goes by
induction on `n`: `n = 0` is the start state (`Locks([])` is the empty table), and for `n > 0` the
call gives the fact at `n - 1`, R1 unfolds the last element, and the guard on that element
(`Guarded` here, `Allowed` in `Valid2PL`) is used by itself. The guide lemma carries
`{:induction false}` so that Dafny's own induction does not hide the call. Placeholders: `s`,
`n <= |s|`, `Guarded(s)`.

| Experiment | Verifier |
|---|---|
| probe `assert Run(s[..n - 1]) >= 0;` | ✗ unknown |
| off R2 `R2_prefix(s, n - 1);` | ✗ postcondition `ensures Run(s[..n]) >= 0` |

`R2_prefix` also needs R1's assert after the call; it is not marked, since R1 already measures it.

### Valid of the new table

**R3 · `var a, b := Tag(m, x), Tag(m, y);` in a forall statement** changes the **context**. To prove
a `forall` over two ids about a new map (`Unique(Drop(m, c))`; `Valid(Locks(h[..n]))` in the
exercise), use a forall statement over those ids. The old fact (`Unique(m)`; `Valid` of the
previous table) is used only at terms of the old map, and the goal has only the new map's. The
mention puts the old terms in, at the statement's own `x` and `y`, and the old fact fires (M165).
It must mention both: the old fact is about two ids at once. Placeholders: `m: map<nat, nat>`,
`c: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert Tag(Drop(m, c), x) == Tag(m, x);` | ✓ known |
| off R3 `var a, b := Tag(m, x), Tag(m, y);` | ✗ forall postcondition `ensures Tag(Drop(m, c), y) != Tag(Drop(m, c), x)` |

The probe shows the new map is read by itself; the missing piece is only the old fact's trigger.

### Proving an exists by contradiction

**R4 · `if forall c :: R(c) ==> !P(c) { … }`** changes the **goal list**. The goal is
`exists c :: R(c) && P(c)`. Outside the branch the negated condition is that exists, so that path
needs nothing. Inside, the condition is known and the `ensures` is still a goal: reach a
contradiction, usually by calling lemmas whose `requires` is the condition (`StaysLow` here,
`StillHeld` in the exercise). Once `false` is known the branch is done. Writing the condition in the
exact shape of the lemma's `requires` saves a step; `if !exists c :: R(c) && P(c)` also works.
Placeholders: `s: seq<int>` with `s[0] <= 0 < s[|s| - 1]`.

| Experiment | Verifier |
|---|---|
| probe `assert s[\|s\| - 1] <= 0;` | ✗ unknown |
| off R4 `StaysLow(s, \|s\|);` | ✗ postcondition `ensures exists c :: 0 <= c < \|s\| - 1 && s[c] <= 0 < s[c + 1]` |
| probe `assert false;` | ✓ known |

The last probe sits after the call: inside the branch, `false` is now known.

### Worked combination

**W1 · R1 + R2 from a start position:** once `s[i]` is an `Add`, the counter stays at least
`Run(s[..i]) + s[i].d` while only `Add`s follow. Induction on `n` from `n = i + 1`: the
extensionality step first (both cases unfold `Run(s[..n])`), then the call at `n - 1` when
`n - 1 > i`. At `n = i + 1` the unfolded `Run` is the claim. This is the shape of `StillHeld`,
with "no `Commit` of `h[i].t` since `i`" for "only `Add`s since `i`".

| Experiment | Verifier |
|---|---|
| off W1 `assert s[..n][..n - 1] == s[..n - 1];` | ✗ postcondition `ensures Run(s[..n]) >= Run(s[..i]) + s[i].d` |
| off W1 `W1_from(s, i, n - 1);` | ✗ postcondition `ensures Run(s[..n]) >= Run(s[..i]) + s[i].d` |

Both errors point at the `if n - 1 > i {` line: the path through the branch.

## Part 2 · `NoCycle`

The domain. A history is **conflict-serializable** when some serial order keeps every conflicting
pair in its order, which holds when the precedence graph has no cycle (M161 states it; H096
proves this direction: a topological order gives an equivalent serial schedule). `EdgeCommit` says
every edge `(a, b)` goes from a transaction that commits before the later Op of `b`. So rank
each transaction by the position of its `Commit` (or `|h|` if it never commits): every edge raises
the rank, and `RankedAcyclic` rules out a cycle. The rank is well defined because nothing of a
transaction follows its `Commit`, so it commits at most once.

Statement: `Valid2PL(h)` gives `Acyclic(PrecEdges(h))`. The milestones are `Rank` and `RankEdge`.

### Naming the positions behind an edge

**R5 · `var i, j :| 0 <= i < j < |s| && e == (s[i], s[j]);`** changes the **context**: it names two
positions behind a member `e` of a set comprehension over positions (`Pairs` here, `PrecEdges` in
the exercise). Membership already says such positions exist; the names are what you need to call a
lemma at them (`SortedAt` here, `EdgeCommit` in the exercise). Placeholders: `s: seq<nat>`, sorted,
`e in Pairs(s)`.

| Experiment | Verifier |
|---|---|
| probe `assert exists i, j :: 0 <= i < j < \|s\| && e == (s[i], s[j]);` | ✓ known |
| off R5 `SortedAt(s, i, j);` | ✗ postcondition `ensures e.0 <= e.1` |

### A function that picks a witness

**R6 · `if exists c :: P(c) then var c :| P(c); c else d`** in a ghost function changes the
**context** wherever the function is used: when the exists holds, `P` of the result is known.
Which witness it picks is not known: to know the result is a given `c`, `P` must have only one
solution (here `Distinct(s)`; in the exercise, "nothing of a transaction follows its `Commit`",
so it commits at most once). The `if exists` guard is required: `var c :| P(c)` is allowed only
where `exists c :: P(c)` is known. Placeholders: `s: seq<nat>`, `x: nat`, `Where(s, x)`.

| Experiment | Verifier |
|---|---|
| off R6 `requires Distinct(s)` | ✗ postcondition `ensures Where(s, x) == c` |
| probe `assert s[Where(s, x)] == x;` | ✓ known |
| probe `var c :\| 0 <= c < \|s\| && s[c] == x;` | ✗ unknown (the such-that error) |
| probe `assert x in s ==> s[Where(s, x)] == x;` | ✓ known |

The third probe (in `R6_guard`) fails with "cannot establish the existence of LHS values that
satisfy the such-that predicate": with no fact about `x`, no witness is known.

### A ghost function as a lambda

**R7 · a lambda `x => Score(x)` for a parameter `r: nat -> nat`** changes the **goal** of the call:
the callee's `requires` about `r(e.0) < r(e.1)` becomes one about `Score(e.0) < Score(e.1)`, because
the verifier applies the lambda by itself (beta reduction), and so does the `ensures` it gives back.
A ghost function may appear in a lambda inside a lemma. In the exercise: `t => Rank(h, t)`.
Placeholders: `E: set<(nat, nat)>`, `p` a climb through `E`, `Ascend` (given, proved).

| Experiment | Verifier |
|---|---|
| probe `assert (x => Score(x))(p[0]) == Score(p[0]);` | ✓ known |
| off R7 `Ascend(E, x => Score(x), p);` | ✗ postcondition `ensures Score(p[0]) <= Score(p[\|p\| - 1])` |

### Worked combination

**W2 · R5 + R7 inside a forall statement:** in a sorted sequence every pair of different values goes
up, so every climb through such pairs ends at least where it starts. A forall statement proves
`Ascend`'s `requires` for every pair: its body names the positions (R5) and calls `SortedAt` at
them. Then `Ascend` with the lambda `x => x` (R7). `NoCycle` is the same shape: the forall
statement's body is a `RankEdge` call, and the lambda is `t => Rank(h, t)`.

| Experiment | Verifier |
|---|---|
| off W2 `SortedAt(s, i, j);` | ✗ forall postcondition `ensures e.0 < e.1` |
| off W2 `Ascend(Steps(s), x => x, p);` | ✗ postcondition `ensures p[0] <= p[\|p\| - 1]` |

## Traps

- **`Locks(h[..n])` does not unfold to `Locks(h[..n - 1])` by itself** (R1). Without the
  extensionality assert, `LockValid`'s forall statement fails ("possible violation of postcondition
  of forall statement"), and `StillHeld` fails both `ensures` at the `if n - 1 > i {` line.
- **`LockValid` needs both old terms mentioned** (R3). Mentioning only `HeldMode(lt, u, j)` or only
  `HeldMode(lt, w, j)` gives the same forall-statement error as mentioning neither.
- **`StillHeld` starts at `n = i + 1`, not at 0.** Its base case is the table right after `h[i]`,
  where the lock is held because `h[i]` was `Allowed`; the verifier gets that from `Valid2PL` by
  itself. Recurse only while `n - 1 > i`.
- **Write the contradiction's condition as `StillHeld`'s `requires`** (R4). Then the call needs no
  bridge: `if forall c :: i < c < j ==> h[c] != Commit(h[i].t) { … }`.
- **Why other transactions' Ops keep the lock, with no step:** an `X` request by another
  transaction on `k` is not `CompatibleReq` while `h[i].t` holds `k`, an `S` grant does not touch
  `ex`, and another transaction's `ReleaseAll` leaves `h[i].t`'s entries. The verifier sees all
  three when it unfolds `Apply` and `Allowed`.
- **`Rank` of a transaction that never commits must be large.** With `else 0` instead of `else |h|`,
  `RankEdge` is false: an edge from a committed transaction into one that never commits would
  lower the rank. The verifier does not always say so the same way. It may report "a
  postcondition could not be proved on this return path" at the opening brace, or "Verification
  out of resource (RankEdge)" at the lemma's name ("0 errors, 1 out of resource"); which one you
  get depends on small details of the rest of your file (the solution here gives the first, a
  learner's own proof gave the second). Here an out of resource is not a slow proof: no extra
  time will make a false `ensures` hold.
- **`Rank` needs its `if exists` guard** (R6). Without it: "cannot establish the existence of LHS
  values that satisfy the such-that predicate".
- **`RankEdge` needs only the `:|` and the `EdgeCommit` call.** That `Rank(h, a)` is exactly the
  `c` `EdgeCommit` names, and that `b`'s `Commit` (if any) comes after `j`, both follow from the
  second clause of `Valid2PL` by themselves. That clause is what makes the rank well defined.
- **`NoCycle` without the forall statement**: "a precondition for this call could not be proved"
  at `RankedAcyclic`. The `requires` is a `forall` over edges, and it is not known until a forall
  statement proves it edge by edge (W2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element replay at a prefix | `assert s[..n][..n - 1] == s[..n - 1];` | R1 |
| a fact about every prefix `s[..n]` | `if n > 0 { L(s, n - 1); assert s[..n][..n - 1] == s[..n - 1]; … }` | R2 |
| a fact from a start position `i` on | `assert …ext…; if n - 1 > i { L(s, i, n - 1); }`, with `requires i < n` | W1 |
| a `forall` about a new table, from one about the old | `forall u, w, j \| … ensures … { var a, b := F(old, u, j), F(old, w, j); }` | R3 |
| prove `exists c :: R(c) && P(c)` by contradiction | `if forall c :: R(c) ==> !P(c) { Lemma(…); }` | R4 |
| name the positions behind a comprehension member | `var i, j :\| 0 <= i < j < \|s\| && … && e == (f(i), g(j));` | R5 |
| a function returning a witness | `if exists c :: P(c) then var c :\| P(c); c else d` | R6 |
| know which witness it picked | a `requires`/fact that `P` has only one solution | R6 |
| pass a ghost function to `r: nat -> nat` | `L(E, x => F(x));` | R7 |
| a lemma's `forall` requires, element by element | `forall e \| e in E ensures Q(e) { PerEdge(e); }` before the call | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
