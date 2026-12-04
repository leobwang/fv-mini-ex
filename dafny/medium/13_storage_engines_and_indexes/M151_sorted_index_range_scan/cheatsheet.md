# M151 · Range scan on a sorted secondary index: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, sequences
and slices `s[b..e]`, sequence membership `x in s`, datatypes. **New here:** the secondary index and
its range scan, what a method call tells the caller (its contract, not its body), and how the
verifier uses a `forall` fact: only at the terms that appear, so a proof sometimes has to *name* a
term (an index `s[e]`, a membership `r in s`) to make a known fact apply. A `forall` statement is
the place to do that for every element at once.

**The secondary index.** The table `t` stores rows in insertion order; a row's RowId is its
position. An index on `key` is a separate sequence `idx` of RowIds sorted by their rows' keys, so
equal keys sit next to each other and every key range `[lo, hi)` (keys with `lo <= key < hi`) is one
contiguous run `idx[b..e]`. A range scan finds the two ends by binary search and returns the run;
outside the run it reads only the O(log n) entries the two searches probe (n = `|idx|`). In this
model an entry holds only a RowId, so each probe looks its key up in the table as `t[idx[m]].key`; a
real index stores the key in the entry and needs no table read. PostgreSQL's B-tree index works this
way: its leaf level is a sorted list of (key, TID) pairs, where a TID names a row by page and slot
number (M149's RowIds); an index scan finds the first entry `>= lo` by descending the tree
(`_bt_first` in `nbtsearch.c`) and reads leaf entries until a key reaches `hi`. Here the tree is
flattened to the sorted list, and `LowerBound` is the descent. `IndexOk` adds that every RowId
appears exactly once, so the run holds *every* matching row, the same answer as a full table scan.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M151` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures` | an `assert` or `forall` statement that supplies the missing fact |
| upper bound below lower bound or above length of sequence | a slice `s[b..e]` where `b <= e <= \|s\|` is not known | prove `b <= e` first (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it, often naming a term (R2, R4) |
| possible violation of postcondition of forall statement | the body of `forall x \| P ensures Q { … }` did not prove `Q` for an arbitrary `x` | an `assert` in the body that names the needed term (R4) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var k :\| P(k);` but no `k` with `P(k)` is known to exist | first make the fact that implies it known, e.g. `assert x in s;` (R4) |
| return statement is not allowed in this context (because it is guarded by a specification-only expression) | code branches on a ghost predicate such as `IndexOk` | test only compiled values; `IndexOk` is a `requires`, already known |

---

## Part 1 · `RangeScan`

Statement: return the RowIds whose key lies in `[lo, hi)` as one slice `idx[b..e]` of the index,
where `b` is the first position with key `>= lo` and `e` the first with key `>= hi` (that is what
the two quantified clauses inside the `exists` say). Also: a RowId is in `out` exactly when it is a
row of `t` with its key in `[lo, hi)`. `LowerBound` is given, verified and frozen; `IndexOk` is
ghost.

### Using what LowerBound promises

**R1 · a method call `y := M(args)`** changes the **context**: it adds `M`'s `ensures`, with the
arguments in place of the parameters, and nothing else. The body is never looked at from the
caller, so a fact only the body gives is unknown. The caller must also prove `M`'s `requires` at the
call (here `IndexOk(t, idx)`, which is `RangeScan`'s own `requires`). In the exercise: after
`b := LowerBound(t, idx, lo)` you know `b <= |idx|` and the two `forall` facts about the keys before
and from `b`, nothing more. Placeholders: `Clamp(x, lo, hi)` with `ensures lo <= y <= hi`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= y <= 10;` | ✓ known |
| probe `assert y == 5;` | ✗ unknown |

**R2 · naming a term: `if c < a { assert ht[c] < 10; }`** changes the **context**. A `forall` fact
is used only at terms that appear in the proof: `forall i :: 0 <= i < a ==> ht[i] < 10` says
something about `ht[c]` only once `ht[c]` is written somewhere (that term is its *trigger*). The
goal `a <= c` names no element, so neither `requires` is applied. In the case `c < a` the assert
names the element at `c`; the first fact (since `c < a`) says it is `< 10`, the second (since
`c <= c`) says it is `>= 15`, so the case is impossible and after the `if` the verifier knows
`a <= c`. The one-line `assert c < a ==> ht[c] < 10;` does the same. In the exercise this is
`b <= e`: both calls speak about `t[idx[e]]`, the first says its key is `< lo`, the second `>= hi`.
Placeholders: `ht: seq<int>`, `a c: nat`, the bounds 10 and 15.

| Experiment | Verifier |
|---|---|
| probe `assert a <= c;` | ✗ unknown |
| probe `assert c < a ==> ht[c] < 10;` | ✓ known |
| off R2 `if c < a { assert ht[c] < 10; }` | ✗ postcondition `ensures a <= c` |

### The slice is the answer

**R3 · an `exists` goal** changes the **goal**: the verifier proves it when a witness appears as a
term of the same shape. After `t := s[a..c]` the term `s[a..c]` is there, so `exists i, j :: … && t
== s[i..j]` is found with `i, j := a, c` and no step. `s[a..|s|]` equals `s[a..]`, but it is not
written as `s[i..]`, so that `exists` is not found until something names `s[a..]`. In the exercise
`out := idx[b..e]` with your `b` and `e` makes the first `ensures` need no step: its four conjuncts
are then the facts of R1 and R2. Placeholders: `s: seq<int>`, `a c: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert exists i, j :: 0 <= i <= j <= \|s\| && t == s[i..j];` | ✓ known |
| probe `assert exists i :: 0 <= i <= \|s\| && u == s[i..];` | ✗ unknown |

### Every row in range is in the slice

**R4 · `forall p | P(p) ensures Q(p) { assert p in ro; }`** changes the **goal list**: the statement
proves `forall p :: P(p) ==> Q(p)` by proving `Q(p)` for one arbitrary `p` with `P(p)` known, and
afterwards that fact is in the context. The body is where a term for this `p` gets named. Here the
`requires` "every locker is on the roster", `forall p :: 0 <= p < |fl| ==> p in ro`, has the trigger
`p in ro`; the goal (some position `i` with `ro[i] == p`) never mentions it, so without the assert
the `requires` is never applied. Once `p in ro` is known, so is a position: `var j :| …` then
succeeds. In the exercise the `requires` is IndexOk's "every RowId appears", `r in idx`, and the goal
is `r in out`, i.e. `r in idx[b..e]`; the position of `r` in `idx` then lies in `[b, e)` by the
keys, with no further step. Placeholders: `fl: seq<int>` (floors), `ro: seq<nat>` (roster).

| Experiment | Verifier |
|---|---|
| probe `var k :\| 0 <= k < \|ro\| && ro[k] == p;` | ✗ unknown |
| off R4 `assert p in ro;` | ✗ forall postcondition `ensures exists i :: 0 <= i < \|ro\| && ro[i] == p` |
| probe `var j :\| 0 <= j < \|ro\| && ro[j] == p;` | ✓ known |

### Worked combination

**W1 · R1 + R2:** two cuts of a height-sorted shelf, at `x <= y`, with `Below(ht, x)` (the first
position whose book is at least `x` tall). Each call adds only its `ensures` (R1); `c <= d` then
needs the book at `d` named in the case `d < c` (R2): the first call says it is shorter than `x`, the
second that it is at least `y`. This is steps 1–2 of the skeleton, on books instead of index
entries.

| Experiment | Verifier |
|---|---|
| off W1 `if d < c { assert ht[d] < x; }` | ✗ postcondition `ensures c <= d <= \|ht\|` |

## Traps

- **`assert b <= e;` alone fails.** It is true, but the verifier has to apply both calls' `ensures`
  at position `e`, and nothing names `t[idx[e]]`. Name it in the case `e < b` (R2).
- **Do not guard the impossible case with code.** `if e < b { return []; }` fails both `ensures`:
  the branch never runs, but nothing in it names `t[idx[e]]`, so the verifier does not know the
  case is impossible, and it knows nothing there that makes `[]` meet the `ensures`. Prove
  `b <= e` instead.
- **The range is half-open.** `e` is the first position with key `>= hi`, so call
  `LowerBound(t, idx, hi)`; `hi + 1` would include keys equal to `hi` and fails the `<==>` `ensures`.
- **An empty `forall` body proves nothing new.** `forall r | … ensures r in out { }` gives "possible
  violation of postcondition of forall statement": the body must name `r in idx` (R4).
- **`IndexOk` is ghost and already known.** Branching on it in code is rejected ("return statement
  is not allowed in this context (because it is guarded by a specification-only expression)"), and
  it is a `requires`, so there is nothing to check.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a verified method | `var b := M(args);` then rely on its `ensures` only | R1 |
| apply a `forall` fact at one position | name the term: `assert s[e] < x;` | R2 |
| rule out a case by contradiction | `if e < b { assert s[e] < x; }` | R2 |
| prove an `exists` | make the witness appear: `out := s[b..e];` | R3 |
| prove a fact for every element | `forall r \| P(r) ensures Q(r) { … }` | R4 |
| use a hypothesis keyed on membership | `assert r in s;` | R4 |
| get the position of a member (not needed in the exercise) | `var p :\| 0 <= p < \|s\| && s[p] == r;` after `r in s` is known | R4 |
| a contiguous run of a sequence | `s[b..e]`, needs `0 <= b <= e <= \|s\|` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
