# H047 · Balanced parentheses: counter = grammar: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` and `while` loops with
invariants, sequences and slices. A `string` is a `seq<char>`. From M020: the unfolding step
`assert s[..k + 1][..k] == s[..k];` for a function that peels off the last element. From M080:
a ghost predicate defined by recursion on a string, and an induction whose hypothesis is a call
you write (`{:induction false}`). **New here:** a grammar predicate with an `exists` inside, a
lemma about a concatenation proved by induction on its second part, cutting a prefix into two
parts, `forall` statements, a `while` loop inside a lemma, a strong induction (the
hypothesis on any shorter slice, not only `s[1..]`), and a loop whose code is frozen, so that
its invariants are the whole proof.

**Words.** A string is **balanced** when its parentheses pair up. The **grammar** `Dyck` builds
balanced strings from the rule `S -> empty | ( S ) S`: a balanced string is empty, or an
opening `'('`, a balanced **inside**, the matching `')'` at some index `i`, and a balanced
**rest** after it. The **depth** of a string is its number of `'('` minus its number of `')'`.
The **counter** test `Ok` reads the string left to right with a running depth: it never goes
below 0, and it ends at 0. The **first return** of a nonempty `Ok` string is the first index
`i >= 1` where the depth of `s[..i + 1]` is back to 0: there the `')'` matches `s[0]`, so `i` is
the split point the grammar asks for. A **strong induction** on `s` may use the statement for
every string shorter than `s`, here the inside `s[1..i]` and the rest `s[i + 1..]`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H047` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, sometimes a line inside `Ok`) | at that return the verifier does not know the `ensures`. An `ensures` written as an `&&` chain is split: one error per failing conjunct, each pointing at it. A second related location in `Ok`'s body names the part of `Ok` that fails | the cut-and-add step (R2) or the induction call (R1, R5) that supplies the missing depth; in `IsDyck`, a missing invariant (R6) |
| possible violation of postcondition of forall statement | the body of a `forall k \| … ensures …` statement does not prove its `ensures` for an arbitrary `k` | a cut and a `DepthApp` call inside the body, for each case of `k` (R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass, do not give the invariant again | an unfolding step in the body, a fact before the loop (R4), or another invariant it rests on (R6) |
| a precondition for this call could not be proved | a milestone or recursive call whose `requires` is not known there (related location: the `requires`, and the part of `Ok` that is missing) | call the induction hypothesis first (R5) |
| upper bound below lower bound or above length of sequence | a slice `s[..k]` with `k` not known to be at most `\|s\|` | a bound invariant such as `i < \|s\|`, first |
| cannot prove termination; try supplying a decreases clause for the loop | a `while` loop whose guard is not a comparison, so Dafny guesses no measure | `decreases \|s\| - i` |
| assertion might not hold | the asserted fact is not known there, or the solver gave up on it (Traps: it can be true) | the step that would supply it |
| Verification out of resource | the verifier gave up, with no line to blame. In `CounterIsGrammar` it is how a missing call shows up (Traps) | look for a missing induction call or milestone call; keep milestones as separate lemmas |

---

## Part 1 · `DepthApp` (milestone)

Statement: `Depth(a + b) == Depth(a) + Depth(b)`. Every later step uses it: a prefix of `s` is
cut into two parts, and its depth is the sum of theirs.

### Induction on the second string

**R1 · induction on `b` in `a + b`, peeling `b`'s last character** changes the **context**.
`Depth` peels off the last character, so `Depth(a + b)` unfolds only when the verifier knows
what `a + b` is without its last character: `a + b[..|b| - 1]`. The assert
`assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];` makes it compare the two sequences element
by element (M020's step, on a concatenation). Then the recursive call at `b[..|b| - 1]` is the
induction hypothesis. The base case needs `a + b == a` for an empty `b`, also an
extensionality step. Placeholders: `Spaces(s)`, the number of `' '` in `s`, which peels its
last character like `Depth`; the statement `Spaces(a) <= Spaces(a + b)`.

| Experiment | Verifier |
|---|---|
| off R1 `assert a + b == a;` | ✗ postcondition `ensures Spaces(a) <= Spaces(a + b)` |
| probe `assert Spaces(a + b) == Spaces(a + b[..\|b\| - 1]) + (if b[\|b\| - 1] == ' ' then 1 else 0);` | ✗ unknown |
| off R1 `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | ✗ postcondition `ensures Spaces(a) <= Spaces(a + b)` |
| off R1 `R1_mono(a, b[..\|b\| - 1]);` | ✗ postcondition `ensures Spaces(a) <= Spaces(a + b)` |

The probe sits before the assert: until the verifier has the concatenation fact, it cannot
unfold `Spaces(a + b)`.

## Part 2 · `JoinOk` (milestone)

Statement: if `s[0] == '('`, `s[i] == ')'`, and the inside `x = s[1..i]` and the rest
`y = s[i + 1..]` both pass the counter, so does `s`. The depth of a prefix of `s` is 1 plus the
depth of a prefix of `x` inside the brackets, and the depth of a prefix of `y` after them.

### Cutting a prefix

**R2 · `assert s[..k] == s[..j] + t;` (cutting a prefix in two)** changes the **context**: the
verifier now sees the prefix `s[..k]` as a concatenation, so a lemma about `a + b` (R1, or
`DepthApp` in the exercise) applies to it. It does not cut sequences by itself. In the exercise
the second part is a prefix of `x` or `y`, which are slices of `s` themselves: `s[..k]` is
`s[..1] + x[..k - 1]` inside the brackets. Placeholders: `s`, `0 <= j <= k <= |s|`, and the
fact `Spaces(s[..j]) <= Spaces(s[..k])`.

| Experiment | Verifier |
|---|---|
| probe `assert s[j..][..k - j] == s[j..k];` | ✓ known |
| off R2 `assert s[..k] == s[..j] + s[j..k];` | ✗ postcondition `ensures Spaces(s[..j]) <= Spaces(s[..k])` |
| off R2 `R1_mono(s[..j], s[j..k]);` | ✗ postcondition `ensures Spaces(s[..j]) <= Spaces(s[..k])` |

The probe shows that a slice of a slice is known by itself; the cut into a concatenation is not.

### Every prefix at once

**R3 · `forall k | R(k) ensures Q(k) { … }` (a forall statement)** changes the **context**: its
body proves `Q(k)` for one arbitrary `k` (it may split cases on `k` and call a lemma at `k`), and
afterwards `forall k :: R(k) ==> Q(k)` is known. `Ok`'s middle conjunct is such a `forall` over
every prefix, so `JoinOk` and `SplitOk` prove it with one forall statement each, with an `if` on
where `k` lies. Placeholders: every `k` from `j` to `|s|`, R2 at each.

| Experiment | Verifier |
|---|---|
| off R3 `R2_cut(s, j, k);` | ✗ forall postcondition `forall k \| j <= k <= \|s\| ensures Spaces(s[..j]) <= Spaces(s[..k])` |

## Part 3 · `FirstReturn` (milestone)

Statement: a nonempty `Ok` string has a first return `i`: `Depth(s[..i + 1]) == 0`, and every
prefix of length 1 to `i` has depth at least 1. The lemma returns `i` as an out-parameter.

### A loop inside a lemma

**R4 · a `while` loop inside a lemma (a ghost loop)** changes the **goal list** like any loop:
invariants on entry, kept by each pass, and the code after it from the invariants and the
negated guard. It can search for a witness and return it. When the guard reads `s[..i + 1]`,
the loop keeps the bound `i < |s|`. Keeping it is the subtle part: a pass could reach
`i + 1 == |s|`, and that case is ruled out only by what the requires says about the whole
string. The requires is about `s`, the guard about `s[..|s|]`: to the verifier they are
different terms until the step `assert s[..|s|] == s;`. Placeholders: the first prefix
`s[..i + 1]` holding at least `n` spaces, given `0 < n <= Spaces(s)`.

| Experiment | Verifier |
|---|---|
| probe `assert Spaces(s[..\|s\|]) >= n;` | ✗ unknown |
| off R4 `assert s[..\|s\|] == s;` | ✗ invariant maintained `invariant i < \|s\|` |

In `FirstReturn` the same step, before the loop, connects `Ok`'s `Depth(s) == 0` to the guard.
The body is only `i := i + 1;`: `Ok` gives the new prefix a depth `>= 0`, and the guard says it
is not 0.

## Part 4 · `SplitOk` (milestone)

Statement: at the first return `i`, `s[0] == '('`, `s[i] == ')'`, and `x = s[1..i]` and
`y = s[i + 1..]` both pass the counter. It is `JoinOk` read backwards and needs no new entry:
the same cuts (R2) and forall statements (R3), now with the depths of `s` known and those of
`x` and `y` to be found. One extra step: unfold `Depth(s[..i + 1])` one character (M020's step),
so that the depths 1 at `i` and 0 at `i + 1` say that `s[i]` is a `')'`.

The ensures is one `&&` chain, and Dafny splits it: each failing conjunct gets its own
"a postcondition could not be proved on this return path", with that conjunct as related
location (and, for `Ok(s[1..i])` or `Ok(s[i + 1..])`, the part of `Ok` inside it). Without the
unfolding step, for example, the errors point at `s[i] == ')'` and at `Ok(s[1..i])`.

## Part 5 · `CounterIsGrammar`

Statement: `Ok(s) <==> Dyck(s)`, with `{:induction false}`, so the induction hypotheses are
calls you write.

### Naming the split point; a strong induction

**R5 · `var i :| P(i);` then calls on the parts** changes the **context**. A known
`exists i :: P(i)` (from unfolding `Dyck(s)`) gives a name `i` with `P(i)`, and nothing else
about it. The calls are the induction hypothesis at two strings that are shorter than `s` but
are not `s[1..]`: a **strong** induction. Dafny accepts their termination with no decreases
clause, as slices of `s`. In the exercise a call on `s[1..]` verifies (`CounterIsGrammar` has
no requires) but gives nothing about the parts: `s[1..]` is the inside and the rest together.
In the guide, `R5_odd` has a requires, so the same call fails there. The other direction needs no `:|`: an `exists` goal (`Dyck(s)` for an
`Ok` string) holds once a witness term and the facts at it are in the proof, here `i` from
`FirstReturn` and `Dyck` of both parts from the hypothesis. Placeholders: `Tree(s)`, a binary
tree in prefix notation (`"."` is a leaf, `'*'` followed by two trees is a node), and the fact
that a tree has odd length.

| Experiment | Verifier |
|---|---|
| probe `assert Tree(s[1..i]) && Tree(s[i..]);` | ✓ known |
| probe `R5_odd(s[1..]);` | ✗ precondition `requires Tree(s)` |
| off R5 `R5_odd(s[1..i]);` | ✗ postcondition `ensures \|s\| % 2 == 1` |
| off R5 `R5_odd(s[i..]);` | ✗ postcondition `ensures \|s\| % 2 == 1` |

An `<==>` is proved as two implications, one `if` each: `if Dyck(s) { … }` must end knowing
`Ok(s)`, and `if Ok(s) { … }` must end knowing `Dyck(s)`.

## Part 6 · `DepthStep` (milestone) and `IsDyck`

`DepthStep(s, i)`: the depth of `s[..i + 1]` is the depth of `s[..i]` plus what `s[i]` adds. It
is M020's unfolding step, `assert s[..i + 1][..i] == s[..i];`, as a lemma, because the frozen
loop calls it: it may be restated, not renamed or deleted.

`IsDyck`: `b <==> Dyck(s)`, computed by one pass with a depth counter `d`. The code is frozen.
It calls `CounterIsGrammar(s)` first, so every return only has to decide `Ok(s)`. Code cannot
call the ghost `Dyck`, `Depth` or `Ok`: it compares characters and adds to `d`, and your
invariants describe `d` through `Depth`.

### Invariants as the whole proof

**R6 · the invariants of a loop whose code is fixed** change the **goal list**. A `return`
inside the loop has every `ensures` as a goal, proved from the invariants and the facts of
this pass, and the invariants are not checked there. In `IsDyck` a bad character or a negative
depth ends the method at once: `Ok(s)` fails at that index or that prefix, and the frozen call
of `CounterIsGrammar` turns that into `!Dyck(s)`. The return after the loop is proved from the
invariants at `i == |s|` alone, about `s[..|s|]`; as in R4, `s[..|s|]` is not `s` to the
verifier, and no line after the loop is yours. An invariant can carry the fact
`s[..|s|] == s`: it does not mention `i`, so it is proved on entry (like the assert) and every
pass keeps it. Placeholders: "`s` has a space", answered at the first `' '`.

| Experiment | Verifier |
|---|---|
| off R6 `invariant s[..\|s\|] == s` | ✗ postcondition `ensures found <==> Spaces(s) > 0` |
| off R6 `invariant Spaces(s[..i]) == 0` | ✗ postcondition `ensures found <==> Spaces(s) > 0` |
| probe `assert Spaces(s[..i + 1]) > 0;` | ✓ known |
| off R6 `R1_mono(s[..i + 1], s[i + 1..]);` | ✗ postcondition `ensures found <==> Spaces(s) > 0` |
| off R6 `assert s == s[..i + 1] + s[i + 1..];` | ✗ postcondition `ensures found <==> Spaces(s) > 0` |
| probe `assert Spaces(s[..\|s\|]) == 0;` | ✓ known |

The first two errors are at the final `return false;`, the last two at `return true;` inside
the loop. The last probe sits after the loop: the invariant at `i == |s|` is known there, about
`s[..|s|]`.

## Traps

- **`{:induction false}` on `CounterIsGrammar`.** Without it, Dafny's automatic induction
  supplies the hypothesis on `s[1..i]` and `s[i + 1..]` by itself: the body with only the `:|`,
  `JoinOk`, `FirstReturn` and `SplitOk` lines, and none of the four recursive calls, verifies
  (probed). With it, the empty body fails with "a postcondition could not be proved on this
  return path", and the calls are yours.
- **The attribute covers one lemma, not the file.** A lemma you add with the statement of
  `CounterIsGrammar` and no attribute verifies with no induction calls, and then one call to it
  fills the hole. The same holds for `DepthApp`: without `{:induction false}` its two asserts
  alone verify, with no recursive call. That is why the review rule in the GOAL asks for the
  attribute on every lemma you add and forbids any other `{:induction …}` attribute.
- **"Verification out of resource" is how some missing calls show up.** In the `Dyck(s)` branch,
  dropping the call on the rest `s[i + 1..]`, or `JoinOk`, gives "Verification out of resource"
  on `CounterIsGrammar`, with no line to look at. Dropping the call on the inside gives a normal
  error at `JoinOk`. Writing `JoinOk`'s proof inline in `CounterIsGrammar` instead of calling it
  runs out of resource even when every step is there (measured at the learner's limit): keep the
  milestones as separate lemmas.
- **`s[..|s|]` is not `s` to the verifier.** `Ok` says `Depth(s) == 0`; a loop that reads
  prefixes ends with facts about `s[..|s|]`. `FirstReturn` needs `assert s[..|s|] == s;` before
  its loop; `IsDyck`, whose code is frozen, needs it as the invariant `s[..|s|] == s`. Without
  it, the error is about the loop's bound in `FirstReturn`, and about the final return in
  `IsDyck`.
- **The bound invariant comes first.** `FirstReturn`'s guard and second invariant read
  `s[..i + 1]` and `s[..k]`; without `1 <= i < |s|` the second invariant fails with "upper bound
  below lower bound or above length of sequence".
- **`Dyck`, `Depth` and `Ok` are ghost.** `b := Dyck(s);` is rejected before verification ("a
  call to a ghost predicate is allowed only in specification contexts").
- **Why `IsDyck`'s code is frozen.** An `ensures` cannot ask for one pass. With a free body,
  two shortcuts verified (probed): a compiled copy of `Depth` plus
  `b := (forall k :: …) && (forall k :: … DepthC(s[..k]) >= 0) && DepthC(s) == 0;` after the call
  of `CounterIsGrammar` (quadratic, no counter, no invariant); and a compiled copy of `Dyck` with
  an equivalence lemma, which does not even need `CounterIsGrammar` (exponential). So the
  counter loop is fixed and only its invariants are yours.
- **The loop body is not yours.** The bound `0 <= i <= |s|` comes with the `for` loop; every
  other fact the returns need must be an invariant (or come from `DepthStep`'s statement),
  since no assert can be added to the frozen code.
- **"Could not be proved" can hit a true assert.** In `JoinOk`, dropping both lines of the final
  cut makes the cut inside the forall (`1 <= k <= i` case) fail too, with "assertion might not
  hold", although it is true and verifies with the cut in place. The solver works on the whole
  lemma at once; restore the missing step, and the other error goes away.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about `F(a + b)` by induction on `b` | `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1]; L(a, b[..\|b\| - 1]);`, and `assert a + b == a;` when `b` is empty | R1 |
| the depth of a prefix from the depths of its parts | `assert s[..k] == s[..j] + t; DepthApp(s[..j], t);` | R2 |
| a fact about every prefix | `forall k \| 0 <= k <= \|s\| ensures Q(k) { if … { cut; call } else { … } }` | R3 |
| search for a witness in a proof | a `while` loop inside a lemma, returning `i` as an out-parameter | R4 |
| connect a fact about `s[..\|s\|]` to `s` | `assert s[..\|s\|] == s;`, or, after a loop whose code is frozen, `invariant s[..\|s\|] == s` | R4, R6 |
| use a known `exists` | `var i :\| 1 <= i < \|s\| && P(i);` | R5 |
| the induction hypothesis on any shorter slice | `L(s[1..i]); L(s[i + 1..]);` (no decreases needed) | R5 |
| prove `A <==> B` | `if A { …; } if B { …; }` | R5 |
| prove an `exists` | have the witness and the facts at it in the proof (a variable, a lemma's ensures) | R5 |
| unfold `Depth(s[..i + 1])` | `assert s[..i + 1][..i] == s[..i];` (M020), in `DepthStep` | |
| prove a frozen loop | invariants only: one per conjunct of the spec, about the scanned part, plus any fixed fact the final return needs | R6 |
| make the recursive calls required | `lemma {:induction false} L(…)` | R1, R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; on a scratch copy outside a problem folder: `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |
