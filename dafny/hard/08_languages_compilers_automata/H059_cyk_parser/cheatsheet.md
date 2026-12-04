# H059 · CYK parser: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma, function or method
**Rn** there (R1's construct is the guide function `Vals`). Toggle its step and watch the same
errors appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices, sets; 2-D arrays (`array2`: `new T[r, c]`, `T[i, j]`, `T.Length0` rows,
`T.Length1` columns) and nested table loops (E095, H042); filling a table by the length of a piece,
with one predicate as the invariant of both loops (H043); ghost predicates that `reads` an array.
**New here:** a set comprehension with an explicit `{:trigger}`, naming the witness of an `exists`
with `:|`, slices of a slice, membership in a comprehension over two variables, set equality by
two `forall` statements, and a table whose cells are sets, specified by its recurrence.

**The model.** A grammar in **Chomsky normal form** (CNF) rewrites a symbol into exactly two
symbols or into one letter. The **nonterminals** are the numbers `0, …, g.n - 1`; `g.start` is the
start symbol. `Bin(A, B, C)` is the rule `A → B C` and `Term(A, c)` the rule `A → c`. `WF(g)`
says every nonterminal mentioned is below `g.n`. `Derives(g, A, w)`: `A` derives the nonempty
word `w`, by `A → w[0]` when `|w| == 1`, otherwise by a rule `A → B C` and a split point
`1 <= k < |w|` with `B` deriving `w[..k]` and `C` deriving `w[k..]`. Example: with the rules
`0 → 1 2`, `1 → 'a'`, `2 → 'b'`, the word `"ab"` is derived from `0` (split `k = 1`). The **CYK**
(Cocke–Younger–Kasami) algorithm decides `Derives(g, g.start, w)` by dynamic programming: the
**piece** `(i, len)` is `w[i..i + len]`, and its **cell** is the set of nonterminals deriving it.
A cell of length 1 comes from the `Term` rules (the spec's `Leaves(g, w[i])`); a longer cell
from the `Bin` rules and the cells of its two parts, for every split (the spec's
`Combine(g, T, i, len)`, which reads the table `T`). In `T`, cell `T[i, len]` holds the piece
`(i, len)`; column `0` is never used. The spec fixes this **recurrence** for the returned table
and asks that `accepts`, which is `g.start in T[0, |w|]`, mean `Derives(g, g.start, w)`: the
work is to prove that the recurrence computes the cells. `Cell(g, w, i, len)` is the ghost
answer for one cell, and `Filled` the table invariant.

**Symbols in the guide.** Words over `'t'` and `'f'` are chains of truth values joined by
implication `Imp(a, b) = a ==> b`. `Val(x, s)`: some full bracketing of `s` has the value `x`
(e.g. `"ftf"` has both values: `(f ⟹ t) ⟹ f` is false, `f ⟹ (t ⟹ f)` is true).
`Vals(s, i, n)` is the set of values of the piece `s[i..i + n]`. `CountT(t)` counts the `'t'`
letters of `t`. `C` is W2's table of counts, `Ready` its invariant, `V` W1's table given as a
function `(j, l) ↦ set of values`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H059` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the missing lemma call (R2, R3), membership (R4), invariant, or the `forall` statement that calls `CellN` on the final table |
| possible violation of postcondition of forall statement | the body of a `forall x \| … ensures Q(x) { … }` does not prove `Q(x)` for an arbitrary `x` | the lemma call or the assert that gives `Q(x)` (R4, R5) |
| assertion might not hold | the asserted fact is not known there | the step before it, often the slice equations (R3) |
| this invariant could not be proved to be maintained by the loop (+ related location: the forall of `Filled`) | one pass of the body does not keep the table invariant | the `CellN` call before the write, or the inner invariant |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | the invariant of the loop before it (the length-1 loop) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires`, here `Filled(g, w, T, len, 0)` | the inner invariant `Filled(g, w, T, len, i)`, which contains it |
| function precondition could not be proved (+ related location: `Combine`'s `requires`) | `Combine(g, T, i, len)` is applied where `T`'s size is not known | the dimensions inside `Filled` |
| index 0 out of range / index 1 out of range | `T[j, l]`: `j < T.Length0` or `l < T.Length1` is not known (or `j` may be negative) | dimensions and `0 <= j` in `Filled` |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `exists` behind a `var … :\| P;` is not known | `P` must be what is known: copy `Combine`'s condition exactly (e.g. `T[i + k, len - k]`, not `T[k, len - k]`) |
| out-parameter 'T' … might be uninitialized | `T` is never assigned (the stub) | allocate it first |
| destructor 'l' can only be applied to datatype values constructed by 'Bin' | `r.l` is read where `r.Bin?` is not known | guard it: `r.Bin? && r.l in …` |
| Warning: Could not find a trigger for this quantifier | the comprehension's only candidate term contains `+` (`w[i..i + len]`). Warnings fail the checker | an explicit `{:trigger …}` (R1) |
| the result of a set comprehension must be finite | Dafny sees no bound for the variable (`set A: nat \| Derives(…)`) | add the bound `A < g.n` |

---

## Part 1 · `Cell` (milestone)

Statement: the set of nonterminals below `g.n` that derive the piece `w[i..i + len]`. It is the
spec of one table cell; `Filled` and `CellN` are stated with it.

### A set comprehension with a trigger

**R1 · `set x {:trigger T(x)} | P(x)`** changes the **context**: `y` is in the set exactly when
`P(y)`, and the verifier uses this at the terms that match `T`. A comprehension is a quantifier,
so it needs a trigger; Dafny never picks a term with `+` in it by itself, and here the only
candidate, `Val(x, s[i..i + n])`, contains `i + n`. Without the annotation Dafny warns "Could not
find a trigger for this quantifier", which the checker rejects (measured; the warning is not an
experiment row, since `guide_sync` records only errors). `Val(x, s)` or `Val(x, s[i..j])` would be
found by itself. The `bool` values are finite; the exercise's `nat` needs the bound `A < g.n`.
Placeholders: `s: seq<char>`, the piece `(i, n)`, a value `x: bool`.

| Experiment | Verifier |
|---|---|
| probe `assert Val(x, s[i..i + n]) ==> x in Vals(s, i, n);` | ✓ known |
| probe `assert x in Vals(s, i, n) ==> Val(x, s[i..i + n]);` | ✓ known |
| probe `assert i < \|s\| ==> Vals(s, i, 1) == {s[i] == 't'};` | ✓ known |

The third probe is the length-1 case: `Val` unfolds once at a one-letter piece, and the set
equality is proved member by member with no step. The same happens in `Cyk`: the spec's
`Leaves(g, w[i])` is `Cell(g, w, i, 1)` with no lemma.

## Part 2 · `Filled` (milestone)

Statement: `T` has `|w|` rows and `|w| + 1` columns; every piece `(j, l)` with `l >= 1` and
`j + l <= |w|` that is shorter than `len`, or of length `len` and starting before `i`, has
`T[j, l] == Cell(g, w, j, l)`. It is the invariant of all three loops of `Cyk`: the length-1 loop
keeps `Filled(g, w, T, 1, i)`, the outer loop `Filled(g, w, T, len, 0)`, the inner loop
`Filled(g, w, T, len, i)`. W2's `Ready` is the same predicate for a table of counts (see *Worked
combinations*). The predicate's body is checked on its own, so it must guard its indices: the
dimensions first, and `0 <= j` (the bound variables are `int`).

## Part 3 · `CellN` (milestone)

Statement: if every piece shorter than `len` is in the table (`Filled(g, w, T, len, 0)`), then
the spec's `Combine` computes the cell `(i, len)`: `Cell(g, w, i, len) == Combine(g, T, i, len)`.
This is the heart of the proof: the definition of `Derives` on one side, the recurrence on the
other. `Cyk` uses it twice: before each write, and on the full table at the end.

### Naming a witness

**R2 · `var k, a, b :| P(k, a, b);`** changes the **context**: when `exists k, a, b :: P` is known,
it names one witness and adds `P` for it. A predicate defined by an `exists` (here `Val`, in the
exercise `Derives`) unfolds by itself one level on a word known to be long enough, so the `exists`
is known (the probe); the names let the proof use the pieces, e.g. call a lemma on them. The guide
lemma carries `{:induction false}`, so its recursive call is the step. Placeholders: `x: bool`, a
word `s` of `'t'` only.

| Experiment | Verifier |
|---|---|
| probe `assert exists k, a, b :: 1 <= k < \|s\| && x == Imp(a, b) && Val(a, s[..k]) && Val(b, s[k..]);` | ✓ known |
| off R2 `R2_allT(b, s[k..]);` | ✗ postcondition `ensures x` |

### Slices of a slice

**R3 · a lemma call that equates slices of a slice** changes the **context**. Unfolding a
predicate on the piece `p = s[i..i + n]` speaks of `p[..k]` and `p[k..]`; the table speaks of
`s[i..i + k]` and `s[i + k..i + n]`. They are equal, but the verifier does not see it by itself.
A lemma with both equations as its `ensures` and an empty body (a sequence equation as a *goal* is
proved element by element) puts them into the context at one call. In `CellN` it is needed in both
directions. Placeholders: the piece `(i, n)`, a split `1 <= k < n`, `x: bool`.

| Experiment | Verifier |
|---|---|
| probe `assert Val(x, s[i..i + k]);` | ✗ unknown |
| off R3 `Pieces(s, i, n, k);` | ✗ postcondition `ensures Val(x, s[i..i + k])` |

The probe sits before the call: `Val` holds of `s[i..i + n][..k]`, and the same word written as
`s[i..i + k]` is a different term until the equation is known.

### Membership in a comprehension over two variables

**R4 · proving `y in set p, q | R(p, q) :: F(p, q)`** changes the **goal** into: find `p, q` with
`R(p, q)` and `y == F(p, q)`. The verifier never invents the witness; it tries terms already in
the proof (here `Imp(a, b)`, so `p = a`, `q = b`). Every condition must then be known *at that
witness*: `a in L` follows from `L == Vals(s, 0, 1)`, but the verifier does not apply that set
equality to `a` until something mentions `a in L`. In `CellN` the witness is the rule
`Bin(A, B, C)` with the split `k`, and the conditions are `B in T[i, k]` and `C in T[i + k, len - k]`.
Placeholders: `L R: set<bool>`, a two-letter `s`, `a b: bool`.

| Experiment | Verifier |
|---|---|
| off R4 `assert a in L && b in R;` | ✗ postcondition `ensures Imp(a, b) in set p, q \| p in L && q in R :: Imp(p, q)` |

### Set equality by two subsets

**R5 · `forall x | x in A ensures x in B { L(x); }`** changes the **context**: it proves the
membership for an arbitrary `x` of `A`, the body may call a lemma at `x`, and afterwards
`A <= B` is known. `A == B` is two of these, one per direction; with both in the context the
equation needs no further step. Placeholders: a piece `(i, n)` of `'t'` letters only.

| Experiment | Verifier |
|---|---|
| off R5 `R2_allT(x, s[i..i + n]);` | ✗ forall postcondition `forall x \| x in Vals(s, i, n) ensures x {` |

## Part 4 · `Cyk`

Statement: the returned table obeys the recurrence (`T[i, 1] == Leaves(g, w[i])`, and
`T[i, len] == Combine(g, T, i, len)` for `len >= 2`), `accepts` is `g.start in T[0, |w|]`, and
`accepts` is true exactly when `g.start` derives `w`. Allocate `T := new set<nat>[n, n + 1]`
with `n = |w|`, fill the length-1 cells with `Leaves` in one loop, then the longer ones by
length (outer loop `len`, inner loop `i`), each with `CellN` and then
`T[i, len] := Combine(g, T, i, len)`. After the loops every cell holds its `Cell` (`Filled` at
`n + 1`). The recurrence `ensures` is about `Combine` on the *final* table, and `Combine` reads
all of `T`, so what the loop's `CellN` calls said about it does not survive the later writes:
call `CellN` once more for every piece, in one `forall` statement with the call as its body
(R5's shape). The `T[i, 1]` ensures needs no step. At the end `Filled` speaks of the piece
`w[0..n]`, and the last `ensures` of `w`: one extensionality step, `assert w[0..n] == w;`, as
at the end of W2.

## Worked combinations

**W1 · R2 + R3 + R4 + R5:** one cell from shorter cells, as a set equality (`CellN`'s shape). The
table is a function `V`, and the combination is `Imp` over two values instead of a rule lookup:
the comprehension has three variables (`k, p, q`). First direction: pick the split and the two
values (R2), move the slices (R3), state the two memberships (R4). Second direction: pick them
from the comprehension (R2) and move the slices (R3); `Val` then holds with that witness.

| Experiment | Verifier |
|---|---|
| off W1 `Pieces(s, i, n, k);` | ✗ assertion `assert a in V(i, k) && b in V(i + k, n - k);` |
| off W1 `assert a in V(i, k) && b in V(i + k, n - k);` | ✗ forall postcondition `forall x \| x in Vals(s, i, n) ensures x in set k, p, q` |
| off W1 `Pieces(s, i, n, m);` | ✗ forall postcondition `ensures x in Vals(s, i, n)` |

**W2 · R3 + a table filled by length:** `C[j, l] == CountT(s[j..j + l])`, filled for
`n := 1 to m + 1` and `i := 0 to m - n + 1` with `Ready(s, C, n, 0)` and `Ready(s, C, n, i)` as
the invariants. The cell `(i, n)` comes from `(i, n - 1)`; unfolding `CountT` on the piece needs
one slice step (R3's equation, as an assert). After the loops the piece `(0, m)` is `s[0..m]`, not
`s`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant Ready(s, C, n, 0)` | ✗ postcondition `ensures c == CountT(s)` · ✗ invariant on entry `invariant Ready(s, C, n, i)` |
| off W2 `invariant Ready(s, C, n, i)` | ✗ invariant maintained `invariant Ready(s, C, n, 0)` |
| off W2 `assert s[i..i + n][..n - 1] == s[i..i + n - 1];` | ✗ invariant maintained `invariant Ready(s, C, n, i)` |
| off W2 `assert s[0..m] == s;` | ✗ postcondition `ensures c == CountT(s)` |

Without the inner invariant the error lands on the **outer** one: the inner loop writes `C`, and
without an invariant the verifier forgets every cell. The exercise combines the two: W1's set
equality is `CellN`, W2's loops and `Ready` are `Cyk`'s loops and `Filled`.

## Traps

- **The recurrence is about the final table.** Without the `forall` statement that calls `CellN`
  on every piece after the loops, the recurrence `ensures` fails ("a postcondition could not be
  proved on this return path"); with the statement but an empty body, "possible violation of
  postcondition of forall statement". `Combine` reads all of `T`, so facts about it from inside
  the loop are lost at the next write.
- **`Cell` needs its trigger and its bound** (R1). Without `{:trigger Derives(g, A, w[i..i + len])}`:
  "Warning: Could not find a trigger for this quantifier", which the checker rejects. Without
  `A < g.n`: "the result of a set comprehension must be finite", before verification.
- **Read a rule's fields behind its constructor.** In `CellN`'s second `:|`, `r.l in T[i, k]`
  without `r.Bin?` gives "destructor 'l' can only be applied to datatype values constructed by
  'Bin'". Copy `Combine`'s condition exactly: with `T[k, len - k]` for `T[i + k, len - k]` the
  `:|` reports "cannot establish the existence of LHS values that satisfy the such-that
  predicate".
- **Slices of slices need a step** (R3). `Derives` unfolds on `w[i..i + len]` to
  `w[i..i + len][..k]`, the table has `w[i..i + k]`. Prefer a small lemma over inline asserts:
  the two equations as asserts verify in the solution's `CellN`, but in a variant with one lemma
  per direction the first of them failed ("assertion might not hold") at the learner limit.
- **A membership through a set equality needs an assert** (R4). `B in Cell(g, w, i, k)` and
  `T[i, k] == Cell(g, w, i, k)` do not give `B in T[i, k]` to the comprehension's witness search;
  asserting the two memberships does.
- **`Filled` must guard its own indices.** Without the dimensions: "index 0 out of range" and
  "index 1 out of range" on its forall, and 7 more errors in `CellN`. Without `0 <= j` (`j` is an
  `int`): "index 0 out of range", and the invariants of `Cyk` fail.
- **While `Filled` is `true`** (the stub), `CellN`'s `ensures` reports "function precondition
  could not be proved" twice: `Combine`'s `requires` needs `T`'s size, which comes from `Filled`.
- **The answer is about `w[0..n]`.** `Filled` gives `T[0, n] == Cell(g, w, 0, n)`, which speaks of
  `w[0..n]`; without `assert w[0..n] == w;` the last `ensures` fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact (a witness, a slice equation, a membership), not a bug
  in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a set of values defined by a ghost predicate on a piece | `set A: nat {:trigger P(A, w[i..i + n])} \| A < bound && P(A, w[i..i + n])` | R1 |
| name the witness of a known `exists` | `var k, B, C :\| 1 <= k < len && … ;` | R2 |
| `w[i..i + n][..k]` is `w[i..i + k]` (and the `[k..]` part) | a lemma with both as `ensures`, empty body, called at `k` | R3 |
| `y` is in a comprehension over two variables | assert each condition at the witness you mean | R4 |
| `A <= B` | `forall x \| x in A ensures x in B { L(x); }` | R5 |
| `A == B` | two `forall` statements, one per direction | R5, W1 |
| a lemma's conclusion at every point | `forall x \| P(x) ensures Q(x) { L(x); }` | R5 |
| table invariant, filled by length | dimensions, then every piece shorter than `len`, or of length `len` before `i`, holds its spec value | W2 |
| loops | outer `len` with the invariant at `(len, 0)`, inner `i` with the invariant at `(len, i)` | W2 |
| the whole word from the piece `(0, n)` | `assert w[0..n] == w;` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
