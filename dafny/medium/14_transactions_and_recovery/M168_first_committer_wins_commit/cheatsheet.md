# M168 · First-committer-wins commit: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, sequences
and slices `s[..k]`, sets and maps (`k in m`, `m[k]`, `m.Keys`), datatypes with destructors, lemmas
and lemma calls, ghost predicates. **New here:** walking a set with `var x :| x in rem;`, the
measure Dafny guesses for `while rem != {}`, an invariant about the part of a set already done, an
early return whose `exists` witness the verifier finds, induction on a prefix for a
neighbours-only predicate, a `ghost` parameter that code passes only to lemmas, and a map
comprehension merged into a map with `+`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M168` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at `return false, store, newest;` (related location `ensures ok <==> …`) | at the early return the verifier cannot show a write conflict: the picked key is not known to be in `ws`, or the test does not imply `cts > start` | no `decreases` (R1), or `invariant rem <= ws.Keys` beside it; test `newest[k] > start`, not `>= start` |
| a postcondition could not be proved on this return path, at the method body's opening `{` (related location `ensures ok <==> …`) | after the loop nothing says the keys of `ws` are free of newer versions | the invariant about the keys done (R2) |
| a postcondition could not be proved (related location: this proposition could not be proved, inside `Installed` or `Indexes`) | `store'` (or `newest'`) does not have the shape `Installed` (or `Indexes`) asks for at the conjunct named | the merge order: `store + (map …)`, `newest + (map …)` (R4) |
| this invariant could not be proved to be maintained by the loop, on the invariant about the keys done | one pass marked `k` done, but only its newest version was tested | call your lemma on `Get(store, k)` (R3, W1) |
| a postcondition could not be proved on this return path, on your lemma's `ensures` | the recursive call is missing, or it is on the wrong end of the chain | recurse on `c[..\|c\| - 1]` (R3) |
| cannot prove termination; try supplying a decreases clause for the loop | a pass does not remove the picked element, so `rem` does not shrink | `rem := rem - {k};` at the end of the pass (R1) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var x :\| x in rem;` where `rem` is not known to be nonempty | pick only inside `while rem != {}` (R1) |
| element might not be in domain | `newest[k]` for a key that may have no version | guard it: `k in newest && newest[k] > start` |
| a precondition for this call could not be proved (related location your lemma's `requires`) | the lemma is called on a chain not known to be nonempty | call it under `if k in newest` (`Indexes` then gives a nonempty chain) |
| ghost variables such as store are allowed only in specification contexts | compiled code (here: the value of `ok`) reads the ghost parameter `store` | compute `ok` from `newest`; `store` goes only in lemma calls, `store'` and specs |
| return statement is not allowed in this context (because it is guarded by a specification-only expression) | the `if` before the early return tests the ghost `store`, so its branch is ghost and may not return | test `newest[k]` instead |
| a call to a ghost predicate is allowed only in specification contexts | code calls `WriteConflict` or `CommittedAfter` | compute `ok` with the loop; ghost predicates go in invariants |

---

## Part 1 · `TryCommit`

The domain. Under **snapshot isolation** (SI) a database keeps several versions of each key. A
transaction `T` gets a start timestamp `start` and reads, for each key, the newest version committed
at or before `start`: its snapshot. Its writes are buffered in a write set `ws` and become visible
only when `T` commits. Two concurrent transactions that both write the same key would lose one update, so SI
adds the **first-committer-wins** rule (FCW): at commit, `T` checks every key it wrote; if some other
transaction committed a version of that key after `T` started (`cts > start`), that transaction was
the first committer, it wins, and `T` aborts. Otherwise `T` commits: each written key gets a new
version stamped with the commit timestamp `clock`, larger than `start` and every timestamp in the store, appended
at the end of its chain. FCW stops lost updates, but not write skew (E119): two transactions with
disjoint write sets both commit.

Statement: return `ok` exactly when no key in `ws` has a version with `cts > start`. If `ok`,
`store'` is the store with `Version(ws[k], clock)` appended to every written key's chain (a key with
no chain gets one), every chain still increases, and `newest'` indexes `store'`. If not, `store'` is
`store` and `newest'` is `newest`. `WriteConflict` looks at every version. The code cannot: `store`
is a `ghost` parameter (the model of the version history), and code sees only the index `newest`,
the commit timestamp of each key's **newest** version. That is what a real FCW check reads (a
per-key "last committed at" field), and a lemma about `Chain` covers the older versions.
`store'` is a ghost out-parameter, so its assignment is ghost code and may read `store`.

### Walking a set

**R1 · `var x :| x in rem;` and `rem := rem - {x};`** changes the **context**. The pick first adds
the goal "`rem` has an element" (known inside `while rem != {}`); afterwards `x in rem` is known and
nothing else about `x`: which element is picked is up to the verifier. Removing it makes `rem`
smaller. For the guard `rem != {}`, Dafny guesses the measure `rem` itself (a set shrinks when it
loses an element), so no `decreases` is needed as long as every pass removes `x`. The guessed
measure is also known to be at most its value on entry, and for a set "at most" means "subset of":
`rem <= s` is known at the loop head with no invariant, so the picked `x` is in `s`. An explicit
`decreases |rem|` replaces the guessed measure: the loop still terminates, but only `|rem| <= |s|`
is known then, and `x in s` needs `invariant rem <= s`. Placeholders: `s: set<int>`, the remaining
part `rem`.

| Experiment | Verifier |
|---|---|
| probe `var y :\| y in s;` | ✗ unknown |
| probe `assert x in rem;` | ✓ known |
| probe `assert x in s;` | ✓ known |
| off R1 `rem := rem - {x};` | ✗ termination `while rem != {}` |
| probe `assert rem <= s;` | ✗ unknown |

The first probe picks outside the loop, where `s` may be empty ("cannot establish the existence of
LHS values"). The last one is in `R1_explicit`, the same loop with `decreases |rem|`.

**R2 · `invariant forall x :: x in s && x !in rem ==> P(x)`** changes the **goal list**: it says what
is known about the part already done, `s - rem`. It holds at the start (nothing is done), each pass
adds the picked `x` after testing it, and at the end `rem` is `{}`, so it covers all of `s`. The
early return needs no invariant. At `return false;` the picked `x` fails the test, and the
postcondition's negated `forall` is an `exists` whose witness `x` is already a term in the proof, so
the verifier finds it by itself. Placeholders: `s: set<int>`, `P(x)` is `x > 0`. In the exercise
`P(k)` is `!CommittedAfter(store, k, start)` and the set is `ws`'s keys.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall x :: x in s && x !in rem ==> x > 0` | ✗ postcondition `ensures b <==> forall x :: x in s ==> x > 0` |
| probe `assert exists y :: y in s && y <= 0;` | ✓ known |
| probe `assert rem == {};` | ✓ known |

### The newest version is the largest

**R3 · a recursive lemma call on a shorter sequence** changes the **context**: the lemma's `ensures`
at the shorter sequence (the induction hypothesis) becomes known. `Rising` (like the exercise's
`Chain`) only compares neighbours, so a fact about all elements needs induction, and Dafny's
automatic induction does not find it. Recurse on the sequence **without the element you compare
against**: for "the first is the smallest" that is `u[1..]`, and the hypothesis says `u[1]` is the
smallest of the rest, while `Rising` at 1 links `u[0]` to `u[1]`. For "the last is the largest" (the
exercise) drop the last: `c[..|c| - 1]`. Placeholders: `u: seq<int>` with `Rising(u)` and `|u| > 0`.

| Experiment | Verifier |
|---|---|
| off R3 `R3_first_is_min(u[1..]);` | ✗ postcondition `ensures forall i :: 0 <= i < \|u\| ==> u[0] <= u[i]` |
| probe `assert forall i :: 1 <= i < \|u\| ==> u[1] <= u[i];` | ✓ known |

The probe is the induction hypothesis, restated on `u` itself: after the call the verifier knows it.

### Building the new store

**R4 · `m + map x | x in s :: F(x)`** (a map comprehension merged into a map) changes the
**context**: the domain of the result is `m.Keys + s`; on `s` the value is `F(x)`, elsewhere it is
`m`'s. On a value in both, the **right** operand of `+` wins, so the new values go on the right.
All three facts are known with no step. Placeholders: `m: map<int, int>`, `s: set<int>`,
`F(x)` is `2 * x`. In the exercise the comprehension ranges over `k in ws` (a map's domain) and
`F(k)` is the chain of `k` plus the new version (for `store'`) or `clock` (for `newest'`).

| Experiment | Verifier |
|---|---|
| probe `r := (map x \| x in s :: 2 * x) + m;` | ✗ postcondition `ensures forall x :: x in s ==> r[x] == 2 * x` |

The probe overwrites `r` with the other merge order: on every `x` in both `s` and `m`, `m`'s old
value wins, so the comprehension's values are lost.

### Worked combination

**W1 · R1 + R2 + R3, with a ghost parameter:** is every number in every sequence of `t` at least
`lo`? The sequences `t` are a `ghost` parameter: code may not read them. Code has only `first`, the
first element of each sequence (a frozen `requires` ties the two). The loop walks the domain of
`first` (R1), `b` tracks the part done (R2), and only `first[x]` is tested. The R3 lemma turns that
test into a fact about the whole sequence `t[x]`: a lemma call is a ghost statement, so it may take
the ghost `t[x]` even inside compiled code.

| Experiment | Verifier |
|---|---|
| off W1 `R3_first_is_min(t[x]);` | ✗ invariant maintained `invariant b <==> forall x, i :: x in t && x !in rem && 0 <= i < \|t[x]\| ==> lo <= t[x][i]` |

The exercise has the same shape with an early return instead of `b`, `newest` (the last element)
instead of `first`, and the merges of R4 after the loop.

## Traps

- **Recurse on the right end.** In a neighbours-only chain, "every `cts` is at most the newest"
  needs the recursive call on `c[..|c| - 1]`. The call on `c[1..]` does not verify (the same
  postcondition error as no call), and for R3's mirror fact the call on `u[..|u| - 1]` fails too.
- **Writing `decreases |rem|` costs a fact.** It replaces the guessed measure, which gave
  `rem <= ws.Keys` at the loop head. Then the early return fails its postcondition. Leave the
  `decreases` out, or add `invariant rem <= ws.Keys`.
- **Test `> start`, not `>= start`.** A version committed exactly at `start` is in the snapshot.
  `>=` makes the early return fail its postcondition.
- **The merge order matters.** `(map …) + store` keeps the old chains for every key that already
  had one; the `Installed` conjunct for the keys of `ws` fails. `(map …) + newest` fails `Indexes`
  the same way.
- **Guard the index.** `newest[k]` for a key with no version is "element might not be in domain",
  and the lemma needs a nonempty chain: put both under `k in newest`.
- **The store is ghost, so the code cannot scan it.** Any compiled use of `store` (in `ok`, or in
  the `if` before the early return) is rejected before verification; the messages are in the
  table above. That is the point: code reads one timestamp per key, and only your lemma connects
  it to every version. A compiled `exists k | k in ws && k in newest :: …` on the index, with a
  `forall` statement calling your lemma, is also fine: it is the same check without the loop.
- **`WriteConflict` and `CommittedAfter` are ghost.** `ok := !WriteConflict(store, ws, start);` is
  rejected before verification ("a call to a ghost predicate is allowed only in specification
  contexts").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| visit every element of a set | `var rem := s; while rem != {} { var x :\| x in rem; …; rem := rem - {x}; }` | R1 |
| termination of that loop | nothing: Dafny guesses `rem`; every pass must remove `x` | R1 |
| the picked element is in `s` | known by itself; with `decreases \|rem\|` add `invariant rem <= s` | R1 |
| "every element done passes the test" | `invariant forall x :: x in s && x !in rem ==> P(x)` | R2 |
| stop at the first counterexample | `if !P(x) { return false; }`: the `exists` witness is found by itself | R2 |
| a fact about every element from a neighbours-only predicate | a lemma with a recursive call on the sequence without the anchor end | R3 |
| "the last is the largest" | recurse on `c[..\|c\| - 1]` | R3 |
| use the lemma in a loop | call it on the current sequence, under its `requires` | W1 |
| add or replace the entries for a set of indices | `m + map x \| x in s :: F(x)` (new values on the right) | R4 |
| code that may not read the model | a `ghost` parameter; code reads a compiled index, lemmas take the model | W1 |
| a lemma about a ghost value inside compiled code | call it as a statement: lemma calls are ghost | W1 |
| a key's chain, empty if absent | `Get(store, k)` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
