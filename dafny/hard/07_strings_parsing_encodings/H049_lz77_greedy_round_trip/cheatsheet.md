# H049 · LZ77: decompress inverts compress: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences, slices `s[..i]`, `s[i..]` and
concatenation `s + t`; a `string` is a `seq<char>`. Induction with `{:induction false}` and a
recursive call (M080, M087), sequence extensionality (`assert s == t;`, M020's R3), and helper
calls whose `requires` must hold first (M087's R3). **New here:** a let-pattern on a pair in an
`ensures`, induction *upward* on a position with `decreases |s| - i`, growing a prefix slice by
one character, a constructor around the goal (`Some(s[..i])` vs `Some(s)`), and a `forall`
statement that turns one lemma call per position into the quantified `requires` of the next call.

**Words.** **LZ77** here is the frozen subset in `problem.dfy`, nothing more. A compressed text is
a list of **tokens**. `Lit(c)` writes the character `c`. `Copy(dist, len)` writes `len`
characters, one at a time, each a copy of the character `dist` positions before it in the output
(`CopyOut`). Because the characters are copied one at a time, a copy may read what it has just
written: with `len > dist` it repeats a pattern (an **overlapping copy**), so
`Decode([Lit('a'), Lit('b'), Copy(2, 5)], "")` is `Some("abababa")`. `Decode(ts, out)` runs the
tokens after the output `out` written so far; it is `None` when a `Copy` reaches before the start
(`dist == 0` or `dist > |out|`): `Decode([Lit('a'), Copy(2, 1)], "")` is `None`. The
**compressor** is greedy: at position `i`, `MatchLen(s, j, i)` is the length of the common run of
`s[j..]` and `s[i..]` (it may run past `i`, which is what makes a copy overlap), and
`Best(s, i, d)` is the (distance, length) of the longest run over the distances `1..d`, the
smallest distance winning ties, and `(0, 0)` when no distance gives a nonempty run (so also for
`d == 0`): `Best("ab", 1, 1)` is `(0, 0)`, not `(1, 0)`. `Compress` looks back at most
`Window = 8` positions and emits `Copy` for a match of at least `MinMatch = 3` characters,
`Lit(s[i])` otherwise: `Compress("aaaa", 0)` is `[Lit('a'), Copy(1, 3)]` and
`Compress("abcabcabc", 0)` is `[Lit('a'), Lit('b'), Lit('c'), Copy(3, 6)]`. `CopiesOk(ts)` says
every `Copy` in `ts` has `1 <= dist <= Window` and `len >= MinMatch`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H049` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of that branch the context does not imply the `ensures`; the error points at the branch (`if …`, `} else {`). An `ensures` made of conjuncts gives one error per failing conjunct, and each related location's caret marks that conjunct | the missing step or call in that branch |
| Related location: this proposition could not be proved | points into the body of a predicate the failing goal uses (`CopiesOk`'s quantifier) | the fact that part needs, e.g. `BestOk`'s result |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | the callee's `requires` is not known at those arguments | an earlier call that supplies it (`BestOk`), or a `forall` statement (R4) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not lower the default measure (the parameters in order); with `i + 1` it goes up | `decreases \|s\| - i`, or the argument that goes down (R2) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary bound variable | the lemma call at that variable (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `s[p - bd]` with `p - bd` not known to be in range | the fact that bounds it (`BestOk`'s `1 <= bd`) before the line |
| value does not satisfy the subset constraints of 'nat' | an `int` expression such as `i - bd` passed where a `nat` is expected, not known `>= 0` | the same bound |
| Warning: Could not find a trigger for this quantifier | a quantifier whose body indexes only by arithmetic on the bound variable (`s[i - d + k]`); warnings fail the checker | quantify over positions `p` and index `s[p]` (Traps) |

---

## Part 1 · `Lz77Correct`

Statement: decoding `Compress(s, 0)` from the empty output gives `Some(s)`, and every `Copy` in
it is in range (`CopiesOk`). Neither half can be proved at position 0 alone: `Compress(s, 0)`
unfolds into `Compress(s, i)` for later `i`, with the output `s[..i]` already written. So the
proof is an induction over every position (milestone `RoundTrip`), built from three smaller
facts: a match is a real match (`MatchLenOk`, `BestOk`), and copying a match rebuilds the next
piece of `s` (`CopyOutOk`). `Decode` and `Compress` unfold one level by themselves on
`[t] + rest`, with no step: `Decode` reads `t` and continues on `rest`.

### A lemma about a pair

**R1 · a let-pattern in an `ensures` and the recursive call on a count** change the **context**.
`ensures var (a, b) := F(x); P(a, b)` names the two parts of the pair `F(x)`; it means
`P(F(x).0, F(x).1)`. Under `{:induction false}` the call `L(s, d - 1);` adds the `ensures` at
`d - 1` (the induction hypothesis), and `F(s, d)` unfolds one level by itself to the pair built
from `F(s, d - 1)`. The pattern also works as a statement, `var (a, b) := F(s, d - 1);`, which
names the parts for the lines after it. Placeholders: `s: string`, `d <= |s|`, and
`Tally(s, d)`, the pair (how many of the first `d` characters are `'a'`, how many are not).

| Experiment | Verifier |
|---|---|
| probe `assert Tally(s, d).0 + Tally(s, d).1 == d;` | ✗ unknown |
| off R1 `R1_tally(s, d - 1);` | ✗ postcondition `ensures var (a, b) := Tally(s, d); a + b == d` |
| probe `var (a, b) := Tally(s, d - 1); assert a + b == d - 1;` | ✓ known |

`BestOk` is this shape on `Best`'s (distance, length) pair. `MatchLenOk` is an induction on its
count `k` too, but `MatchLen` moves `j` and `i` up while `k` goes down: the call is at
`j + 1, i + 1, k - 1`, and it needs R2's `decreases` on `k`.

### Induction upward on a position

**R2 · `decreases |s| - i` and the call at `i + 1`** change the **goal list** and the
**context**. Dafny's default measure is the parameters in order; `i` goes up, so it rejects the
call (termination). `decreases |s| - i` says what goes down: the distance to the end. The call then
adds the `ensures` at `i + 1`, with whatever other arguments the function itself passes there
(`out + [s[i]]`). A call at `i` itself does not go down, clause or not. Placeholders: `s`, `i <= |s|`,
`out: string`, `Maybe` (E097's stand-in for `Option`: `Nothing` or `Just(get)`), and
`Acc(s, i, out)`, which appends `s[i]`, `s[i + 1]`, … to `out` one at a time and returns
`Just(out)` at the end.

| Experiment | Verifier |
|---|---|
| off R2 `decreases \|s\| - i` | ✗ termination `R2_up(s, i + 1, out + [s[i]]);` |
| probe `R2_up(s, i, out);` | ✗ termination `R2_up(s, i, out);` |
| off R2 `R2_up(s, i + 1, out + [s[i]]);` | ✗ postcondition `ensures Acc(s, i, out).Just? && \|Acc(s, i, out).get\| == \|out\| + \|s\| - i` · ✗ postcondition `ensures Acc(s, i, out).Just? && \|Acc(s, i, out).get\| == \|out\| + \|s\| - i` |

Without the call the error comes twice, once per half of the `&&`. Each error's related
location puts its caret on its own half: one on `.Just?`, one on the `==`. `RoundTrip`, `CopyOutOk` (where `l` goes down as `i` goes up, so `decreases l` and
`decreases |s| - i` both work) and your `CopiesOk` lemma all recurse upward like this.

### Growing the prefix by one character

**R3 · `assert s[..i] + [s[i]] == s[..i + 1];` and `assert s[..i] == s;`** change the
**context**. When the accumulator starts as the prefix already read, `s[..i]`, one step appends
`s[i]`, giving `s[..i] + [s[i]]`. The induction hypothesis is about `s[..i + 1]`, a different term:
the first assert compares the two sequences element by element (extensionality), so the call's
`ensures` applies. At the end (`i == |s|`) the result is `Just(s[..i])` and the goal is
`Just(s)`. The verifier knows the first (probe) but does not compare strings inside `Just(…)` by
itself: the second assert. Placeholders: as in R2.

| Experiment | Verifier |
|---|---|
| off R3 `assert s[..i] + [s[i]] == s[..i + 1];` | ✗ postcondition `ensures Acc(s, i, s[..i]) == Just(s)` |
| probe `assert Acc(s, i, s[..i]) == Just(s[..i]);` | ✓ known |
| off R3 `assert s[..i] == s;` | ✗ postcondition `ensures Acc(s, i, s[..i]) == Just(s)` |

In `RoundTrip` the `Lit` case is the first step exactly, and the last case (`i == |s|`) is the
second: `Decode([], s[..i])` is `Some(s[..i])`, and the goal is `Some(s)`. In `CopyOutOk`, one
copied character turns `s[..i]` into `s[..i] + [s[i - d]]`; the requires at `p == i` says
`s[i - d] == s[i]`, so the step may be written with either character.

### Many lemma calls at once

**R4 · `forall p | R(p) ensures Q(p) { L(…p…); }`** changes the **context**. It proves `Q(p)` for
an arbitrary `p` in range, here by one lemma call whose arguments are computed from `p` (the offset
`p - lo` into the slice `s[lo..]`), and then `forall p :: R(p) ==> Q(p)` is known. That is how a
quantified `requires` of the next call is established (or a quantified `ensures`, as in the guide).
Placeholders: `s`, `lo <= |s|`, `c: char`, E096's `AllSame(s, c)` (every character of `s` is `c`,
from the front), and `SameAt(s, c, k)`, the lemma that reads `AllSame` at position `k`.

| Experiment | Verifier |
|---|---|
| probe `assert forall p :: lo <= p < \|s\| ==> s[p] == c;` | ✗ unknown |
| probe `forall p \| lo <= p < \|s\| ensures s[p] == c { }` | ✗ forall postcondition `forall p \| lo <= p < \|s\| ensures s[p] == c { }` |
| off R4 `forall p \| lo <= p < \|s\| ensures s[p] == c { SameAt(s[lo..], c, p - lo); }` | ✗ postcondition `ensures forall p :: lo <= p < \|s\| ==> s[p] == c` |

In `RoundTrip`'s `Copy` case, `CopyOutOk`'s `requires` is `forall p :: i <= p < i + bl ==>
s[p - bd] == s[p]`. `MatchLenOk` gives it at one offset `k = p - i` from the match start, so the
`forall` statement calls `MatchLenOk` once per `p`. The bound variable is a position `p`, not an
offset (Traps).

### Putting it together

`RoundTrip` names `Best`'s pair as `Compress` does and calls `BestOk` first: the bounds `1 <= bd`
and `bl == MatchLen(…)` are what the `forall` line, `MatchLenOk` and `CopyOutOk` need. Then the
two cases of `Compress` and the end case, each closed by the calls above and R2's hypothesis.
`CopiesOk` needs a second induction of the same shape, a lemma you write: the `BestOk` call gives
the range of the one new `Copy`, and the hypothesis covers the rest of the list.

## Traps

- **`{:induction false}` on the milestones.** Without it Dafny's automatic induction proves `BestOk`
  with an empty body, and `RoundTrip` and a `CopiesOk` lemma verify with no recursive call. With
  it, those bodies fail with "a postcondition could not be proved on this return path" and the
  calls are required. The GOAL's review rule asks for it on every lemma you add, and forbids any
  other `{:induction …}` attribute. `./check` does not see the attributes: a proof that drops
  them still passes, so the rule is yours to keep. `Lz77Correct` itself has no attribute: it is not an induction,
  and its empty body fails anyway.
- **Position 0 is too weak.** No induction on `Lz77Correct`'s statement works: after one token the
  output is no longer `""`. Generalize to every `i` with the output `s[..i]` (`RoundTrip`).
- **Quantify over positions, not offsets.** `requires forall k :: 0 <= k < l ==> s[i - d + k] == s[i + k]`
  gives "Warning: Could not find a trigger for this quantifier", which fails the checker; the
  verifier then cannot use it, and `CopyOutOk`'s own step and its call at `i + 1` fail too. Write
  `forall p :: i <= p < i + l ==> s[p - d] == s[p]`: the overlap needs no special case.
- **`BestOk` first.** Without it in `RoundTrip`: "index out of range" on the `forall` line, "a
  precondition for this call could not be proved" at `MatchLenOk` and `CopyOutOk`, and "value
  does not satisfy the subset constraints of 'nat'" for `i - bd`. In your `CopiesOk` lemma: the
  postcondition error, with "this proposition could not be proved" inside `CopiesOk`.
- **Three errors on `BestOk`'s one `ensures`.** Without the recursive call it fails once per
  conjunct after the `==>`: `1 <= bd`, `bd <= d` and `bl == MatchLen(…)`. The three errors share
  one line (the `if`), but each related location puts its caret on its own conjunct (the first
  `<=`, the second `<=`, the `==`): read the carets, not just the error line.
- **`Some(s[..i])` is not `Some(s)` to the verifier** at `i == |s|` until `assert s[..i] == s;`
  (R3). A bare sequence goal would not need it.
- **Default termination.** A lemma whose `i` (or `j`) goes up needs a `decreases` clause:
  "cannot prove termination; try supplying a decreases clause" at each recursive call.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name the parts of a pair | `ensures var (a, b) := F(x); P(a, b)`, or the statement `var (a, b) := F(x);` | R1 |
| induction on a count | `if d > 0 { L(s, d - 1); }` in `lemma {:induction false} L` | R1 |
| induction upward on a position | `decreases \|s\| - i` and `if i < \|s\| { L(s, i + 1); }` | R2 |
| the prefix grows by one character | `assert s[..i] + [s[i]] == s[..i + 1];` before the call at `i + 1` | R3 |
| the end case under a constructor | `assert s[..i] == s;` when `i == \|s\|` and the goal is `Some(s)` | R3 |
| a quantified `requires` from one lemma per position | `forall p \| lo <= p < hi ensures Q(p) { L(…, p - lo); }` | R4 |
| a quantifier Dafny can trigger | over positions: `forall p :: i <= p < i + l ==> s[p - d] == s[p]` | |
| `Decode` / `Compress` one step | nothing: they unfold one level on `[t] + rest` by themselves | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; on a scratch copy outside the repo, `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |
