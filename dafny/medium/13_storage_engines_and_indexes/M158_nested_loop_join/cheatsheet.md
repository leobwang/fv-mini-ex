# M158 · Nested-loop join computes Join in nested-loop order: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
and slices `s[..k]`, datatypes, tuples, lemmas. **New here:** the relational equi-join and its
nested-loop order, an "append at the back" lemma for a function that recurses from the front,
moving a lemma's fact onto a growing prefix, the whole prefix `s[..|s|]`, and nested loops whose
inner invariant restates the outer one.

**The join.** A relation is a table of rows; here a row is `Row(key, val)`, a join key and one
payload column. The equi-join of `R` and `S` on `key` outputs one triple `(r.key, r.val, s.val)`
for every pair of rows `r` in `R`, `s` in `S` with `r.key == s.key`. SQL joins have bag semantics:
two equal rows in `R` give two copies of each of their triples, and the spec keeps them. The
nested-loop join is the operator a database falls back on when no index or hash table helps
(PostgreSQL's `Nested Loop` node, with `R` as the outer and `S` as the inner relation): for each
row of `R`, scan all of `S`. Its output order is fixed: all of `R[0]`'s triples in `S` order, then
`R[1]`'s, and so on. `Matches(r, S)` is `r`'s triples and `Join(R, S)` is all of them in that order,
so the spec pins down the exact output sequence, not just which triples appear.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M158` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an `assert` or lemma call that supplies the missing fact (R1, R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `j + 1` | a lemma call and prefix step in the body (R2); for the outer invariant, a missing inner invariant (R4) or a missing step after the inner loop |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | for an inner loop: the outer invariant must give it at `j = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| lower bound out of range (on `s[1..]` in an assert) | the slice needs `1 <= \|s\|`, and `s` may be empty there | put the assert under `if \|s\| > 0 { … }` (R1) |
| a call to a ghost function is allowed only in specification contexts | code calls `Matches` or `Join` | compute `out` in code; keep `Join` in invariants and asserts |

---

## Part 1 · `NLJoin`

Statement: return `out == Join(R, S)`, computed by two nested loops over `R` and `S`, appending one
triple per matching pair. The specs recurse from the front (`R[0]`, then `R[1..]`), while the loops
grow `out` at the back, one row at a time: every proof step below bridges those two directions.
`Matches` and `Join` are ghost: specs, invariants and asserts may use them, code may not.

### One more element at the back

**R1 · `assert (s + [x])[1..] == s[1..] + [x];`** changes the **context**. A front-recursive
function like `Fits` (the guide's "books no taller than `h`") says nothing directly about
`s + [x]`: that takes a lemma, proved by induction on `s`. Dafny supplies the induction by itself
(the lemma at `s[1..]`), but that hypothesis speaks of `s[1..] + [x]`, while unfolding
`Fits(s + [x], h)` gives `(s + [x])[1..]`. The assert compares the two sequences element by element
(extensionality); afterwards they are the same term and the hypothesis applies. It sits under
`if |s| > 0`: written unguarded, `s[1..]` may be out of range, and Dafny reports "assertion might
not hold" plus "lower bound out of range" on `s[1..]`. The exercise needs
this twice, once per level: `Matches(r, S + [s])` and `Join(R + [r], S)`. Placeholders:
`s: seq<int>`, `x h: int`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + [x])[0] == s[0];` | ✓ known |
| off R1 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Fits(s + [x], h) == Fits(s, h) + (if x <= h then [x] else [])` |

### Using the lemma on a growing prefix

**R2 · `R1_FitsAppend(s[..j], s[j], h);` with `assert s[..j + 1] == s[..j] + [s[j]];`** changes the
**context**. The call makes the lemma's `ensures` known at those arguments: a fact about
`Fits(s[..j] + [s[j]], h)`. A loop invariant speaks of the prefix `s[..j + 1]` instead, and the
verifier does not see that the two are equal until the assert compares them. Both steps are needed:
the lemma gives the fact, the assert moves it onto the prefix. In the exercise the inner loop does
this with `Matches` on `S[..j]`, and the outer loop with `Join` on `R[..i]`. Placeholders:
`s: seq<int>`, `j: nat` with `j < |s|`, `h: int`.

| Experiment | Verifier |
|---|---|
| probe `assert Fits(s[..j] + [s[j]], h) == Fits(s[..j], h) + (if s[j] <= h then [s[j]] else []);` | ✗ unknown |
| off R2 `R1_FitsAppend(s[..j], s[j], h);` | ✗ postcondition `ensures Fits(s[..j + 1], h) == Fits(s[..j], h) + (if s[j] <= h then [s[j]] else [])` |
| probe `assert Fits(s[..j + 1], h) == Fits(s[..j] + [s[j]], h);` | ✗ unknown |
| off R2 `assert s[..j + 1] == s[..j] + [s[j]];` | ✗ postcondition `ensures Fits(s[..j + 1], h) == Fits(s[..j], h) + (if s[j] <= h then [s[j]] else [])` |

The first probe fails because the lemma has not been called yet: an `ensures` of a lemma is known
only where the lemma is called, even though the lemma itself verifies.

### The whole prefix

**R3 · `assert s[..|s|] == s;`** changes the **context**. After `for j := 0 to |s|` the invariant
holds at `j = |s|`, so it speaks of `Fits(s[..|s|], h)`; the `ensures` speaks of `Fits(s, h)`. Those
are different terms to the verifier until the assert compares the two sequences. The exercise needs
it after the inner loop (`S[..|S|]`, to reach `Matches(R[i], S)`) and after the outer loop
(`R[..|R|]`). Placeholders: `s: seq<int>`, `h: int`, the loop's `out`.

| Experiment | Verifier |
|---|---|
| probe `assert out == Fits(s[..\|s\|], h);` | ✓ known |
| probe `assert out == Fits(s, h);` | ✗ unknown |
| off R3 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures out == Fits(s, h)` |

### Nested loops

**R4 · the inner loop's invariant** changes the **goal list**. A loop forgets every fact about the
variables it assigns, so an inner loop that changes `c` (or `out`) forgets what the outer invariant
said about it. The inner invariant must restate that, plus the inner progress: `c == i * m + j`.
At `j = 0` it is the outer invariant; at `j = m` it gives the outer invariant at `i + 1`. Without it
the error shows on the **outer** invariant, which is the loop whose proof broke. Placeholders:
`n m: nat`, the counter `c`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant c == i * m + j` | ✗ invariant maintained `invariant c == i * m` |
| probe `assert c == i * m;` | ✗ unknown |
| probe `assert c == i * m + m;` | ✓ known |

The first probe sits inside the inner loop: even on its first pass the verifier does not know the
outer fact there, only the inner invariant.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** copy every book of a bookcase `sh: seq<seq<int>>`, shelf by shelf, one
book at a time, and prove `out == AllBooks(sh)`, where `AllBooks` recurses from the front like
`Join`. The outer invariant says `out` is the books of the shelves already copied; the inner one
restates it and adds the books of shelf `i` already copied (R4). After the inner loop: the append
lemma for `AllBooks` (proved as R1) and the prefix step (R2). After the outer loop: the whole
bookcase (R3).

| Experiment | Verifier |
|---|---|
| off W1 `assert (sh + [s])[1..] == sh[1..] + [s];` | ✗ postcondition `ensures AllBooks(sh + [s]) == AllBooks(sh) + s` |
| off W1 `invariant out == AllBooks(sh[..i])` | ✗ postcondition `ensures out == AllBooks(sh)` · ✗ invariant on entry `invariant out == AllBooks(sh[..i]) + sh[i][..j]` |
| off W1 `invariant out == AllBooks(sh[..i]) + sh[i][..j]` | ✗ invariant maintained `invariant out == AllBooks(sh[..i])` |
| off W1 `W1_AllAppend(sh[..i], sh[i]);` | ✗ invariant maintained `invariant out == AllBooks(sh[..i])` |
| off W1 `assert sh[..i + 1] == sh[..i] + [sh[i]];` | ✗ invariant maintained `invariant out == AllBooks(sh[..i])` |
| off W1 `assert sh[..\|sh\|] == sh;` | ✗ postcondition `ensures out == AllBooks(sh)` |

W1's inner loop needs **no** R2 or R3 step: its invariant has the bare slice `sh[i][..j]`, not a
function of it, and an equation between sequences such as `(A + B[..j]) + [B[j]] == A + B[..j + 1]`
is proved element by element with no help. The steps are needed only where a slice is the argument
of a function. In the exercise the inner invariant has `Matches(R[i], S[..j])`, so there the inner
loop needs them too.

## Traps

- **Two levels, two lemmas.** The inner loop needs the `Matches` append lemma, the outer loop the
  `Join` append lemma. Each is called before the step it explains, at the prefix and the next row:
  `MatchesAppend(R[i], S[..j], S[j])`, `JoinAppend(R[..i], S, R[i])`.
- **The inner invariant restates all of `out`.** `out == Join(R[..i], S) + Matches(R[i], S[..j])`.
  Leaving out the first part (or the whole invariant) breaks the outer invariant: "this invariant
  could not be proved to be maintained by the loop" on `out == Join(R[..i], S)`.
- **The triple's order is fixed.** `(r.key, r.val, s.val)`: the outer row's payload first.
  `(R[i].key, S[j].val, R[i].val)` fails the inner invariant.
- **Keep duplicates.** Bag semantics: do not skip a row because an equal row was already joined.
  The spec counts every pair.
- **`Matches` and `Join` are ghost.** `out := Join(R, S);` is rejected before verification ("a call
  to a ghost function is allowed only in specification contexts").
- **A lemma that verifies is not yet a known fact.** Its `ensures` is known only where you call
  it (R2's first probe).
- **No step for regrouping.** `(A + B) + [t]` and `A + (B + [t])` are equal to Dafny with no help,
  and so are equations built from `+`, slices and singletons, such as
  `(A + B[..j]) + [B[j]] == A + B[..j + 1]`: extensionality steps are needed where such a slice is
  the argument of a function (W1).
- **Guard the R1 assert.** `assert (S + [s])[1..] == S[1..] + [s];` outside `if |S| > 0` gives
  "lower bound out of range" on `S[1..]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `F(s + [x])` for a front-recursive `F` | a lemma, body `if \|s\| > 0 { assert (s + [x])[1..] == s[1..] + [x]; }` | R1 |
| that lemma's fact at a loop's prefix | `L(s[..j], s[j]); assert s[..j + 1] == s[..j] + [s[j]];` | R2 |
| from the invariant at `j = \|s\|` to the whole sequence | `assert s[..\|s\|] == s;` | R3 |
| an inner loop that changes the outer loop's variable | inner `invariant` = outer value + inner progress | R4 |
| the outer invariant of a nested-loop join | `invariant out == Join(R[..i], S)` | W1 |
| append one triple | `out := out + [(R[i].key, R[i].val, S[j].val)];` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
