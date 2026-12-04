# M087 · Prefix-free codes decode uniquely: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences, slices `s[1..]` and
concatenation `s + t`; a `string` is a `seq<char>`. The prefix operator `p <= s` (E096), E098's
Cancel step `assert x == (a + x)[|a|..];`, and induction on several strings with
`{:induction false}` (M080). **New here:** mentioning that a string is a prefix of a
concatenation, a quantifier over two different positions read backwards, the order of helper
lemma calls (a `requires` is a goal at the call), and induction on two sequences at once whose
hypothesis needs a step before it can be called.

**Words.** A **code** is a list of strings `code: seq<string>`; `code[i]` is the **codeword** of
**symbol** `i`. A **message** is a list of symbols `m: seq<nat>`, and `InRange(code, m)` says each
of them has a codeword. `Enc(code, m)` is the **encoding**: the codewords of `m[0]`, `m[1]`, …
written one after another, so with `code == ["0", "10", "11"]`, `Enc(code, [1, 0, 2]) == "10011"`.
`p <= s` says `s` starts with `p` (`p` is a **prefix** of `s`; every string is a prefix of
itself). Two strings are **comparable** when one is a prefix of the other. The code is
**prefix-free** when every codeword is non-empty and the codewords of two different symbols are
never comparable (`["0", "10", "11"]` is; `["0", "01"]` is not). Such a code **decodes uniquely**:
reading the encoding from the front, exactly one codeword fits at each point, so the encoding
determines the message. Both clauses matter: with `code == [""]`, `[0]` and `[]` both encode to
`""`, and with `code == ["1", "1"]` (two symbols, one codeword) `[0]` and `[1]` do.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M087` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that branch does not imply that `ensures` | the missing fact as an `assert` (R1), or the induction hypothesis (R4) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at a lemma call, the verifier does not know the callee's `requires` at those arguments | establish that fact before the call: an earlier step or call (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments are not known to be smaller | call on the tails `s[1..]`, not on `s` itself (R4) |
| lower bound out of range | a slice `s[1..]` where `1 <= \|s\|` is not known | put the call under `if \|s\| > 0` (R4) |
| index out of range | `s[0]` where `\|s\| > 0` is not known | the same guard |

---

## Part 1 · `PrefixesComparable`

Statement: if `a + x == b + y`, then `a` and `b` are comparable: `a <= b` or `b <= a`. Both start
the same string, so the shorter one is a prefix of the longer one.

**R1 · `assert u <= u + v;`** changes the **context**. That `u` is a prefix of `u + v` is true and
proved as soon as it is asked, but the verifier never asks it by itself: from a hypothesis about
the whole strings (`u + v == w + z`) it gets nothing about `u` and `w` (first probe). After the
step, `u` and `w` are both prefixes of one string, and the verifier compares them by their lengths
on its own (second probe). Asking `u <= w + z` instead works the same way. In the guide the lengths
are equal, so the two prefixes are equal. Placeholders: `u v w z: string` with
`u + v == w + z` and `|u| == |w|`.

| Experiment | Verifier |
|---|---|
| probe `assert u == w;` | ✗ unknown |
| off R1 `assert u <= u + v;` | ✗ postcondition `ensures u == w` |
| probe `assert u <= w && w <= u;` | ✓ known |

`PrefixesComparable` is the same step without the length hypothesis: once one of the two prefix
facts is in the context, the verifier settles `a <= b || b <= a` by itself, whichever is
shorter. An `if` on `|a| <= |b|` that handles only one case does not: the other case is still
open.

---

## Part 2 · `Unique`

Statement: with a prefix-free code, two messages in range with the same encoding are equal. The
lemma carries `{:induction false}`: without it, Dafny's automatic induction supplies the induction
hypothesis by itself, so here it is a call you write (R4).

### Two different positions

**R2 · a quantifier over two different positions** (`forall i, j :: … && i != j ==> Q(i, j)`)
changes the **context**. At positions whose terms occur in the proof, the verifier reads it
backwards with no step: when `Q` fails at `i, j`, then `i == j`. It says nothing about a position
and itself, which is why the last probe fails (at `k == i`). There is no step to toggle, so the
entry is probes only. Placeholders: `ws: seq<string>` with
`Initials(ws)` (every word non-empty, and words at different positions start with different
characters), positions `i`, `j` in range.

| Experiment | Verifier |
|---|---|
| probe `assert \|ws[i]\| > 0;` | ✓ known |
| probe `assert ws[i][0] == ws[j][0] ==> i == j;` | ✓ known |
| probe `assert ws[i] == ws[j] ==> i == j;` | ✓ known |
| probe `assert forall k :: 0 <= k < \|ws\| ==> ws[k][0] != ws[i][0];` | ✗ unknown |

`PrefixFree`'s second clause has this shape with `Q(i, j)` = "`code[i]` is not a prefix of
`code[j]`". Once `PrefixesComparable` has put "the first codewords are comparable" in the context,
the verifier concludes that the two first symbols are the same, with no step.

### Calling a helper in the right order

**R3 · a helper lemma call `L(args);`** changes the **context**: `L`'s `requires` at `args` is a goal
right there, and `L`'s `ensures` is known after it. So the facts its `requires` needs must come
first. In the guide, `Drop` (E098's Cancel under another name) needs `ws[i] + v == ws[i] + z`,
which holds only once `i == j`. The first step writes down the first character of `ws[i] + v`, and
R2's quantifier then gives `i == j` by itself. The first probe calls `Drop` before that step.
Placeholders: `ws` with `Initials(ws)`, positions `i`, `j`, strings `v z` with
`ws[i] + v == ws[j] + z`.

| Experiment | Verifier |
|---|---|
| probe `Drop(ws[i], v, z);` | ✗ precondition `requires a + x == a + y` |
| off R3 `assert (ws[i] + v)[0] == ws[i][0];` | ✗ precondition `requires a + x == a + y` |
| probe `assert i == j;` | ✓ known |
| off R3 `Drop(ws[i], v, z);` | ✗ postcondition `ensures v == z` |

In `Unique` the order is the same: `PrefixesComparable` first (it makes the first symbols equal),
then `Cancel` on the first codeword and the two encoded rests, whose `requires`
`a + x == a + y` holds only after that.

### Induction on two sequences

**R4 · `{:induction false}` and the call `L(p[1..], s[1..]);`** change the **context**: the call
adds the lemma's own `ensures` at both tails (the induction hypothesis). It sits under
`if |p| > 0 && |s| > 0`, which keeps both slices in range. When one string is empty, the predicate
unfolds one level and settles the case by itself (first probe). A call on `p` and `s` themselves is
not smaller (termination), and a call outside the `if` slices a string that may be empty: Dafny
says "lower bound out of range" (third probe). Placeholders: `p s: string`, M080's `Pre(p, s)`
("`p` is a prefix of `s`" as a recursion); the lemma says `Pre` is antisymmetric.

| Experiment | Verifier |
|---|---|
| probe `assert \|p\| == 0 ==> \|s\| == 0;` | ✓ known |
| probe `R4_antisym(p, s);` | ✗ termination `R4_antisym(p, s);` |
| probe `R4_antisym(p[1..], s[1..]);` | ✗ lower bound out of range |
| off R4 `R4_antisym(p[1..], s[1..]);` | ✗ postcondition `ensures p == s` |

In `Unique` the recursive call has a `requires` that the tails do not get for free:
`Enc(code, m1[1..]) == Enc(code, m2[1..])` is R3's `Cancel` result. So the call comes last. The
cases where a message is empty need nothing: `Enc` unfolds one level, an empty message encodes to
`""`, and a non-empty one starts with a non-empty codeword.

## Traps

- **`{:induction false}` on `Unique`.** Without it, automatic induction supplies the hypothesis:
  `PrefixesComparable` and `Cancel` alone verify, with no recursive call. With it, the same body
  fails with "a postcondition could not be proved on this return path", and the call is required.
  `R4_antisym` carries it for the same reason (without it, an empty body verifies).
- **The attribute covers one lemma, not the file.** A helper with `Unique`'s statement, no attribute
  (or `{:induction m1, m2}`), and a body with the two calls but no recursive call verifies under
  `./check`; `Unique`'s body is then one call of it. That is why the GOAL's review rule asks for
  `{:induction false}` on every lemma you add (with it, that helper fails) and forbids any other
  `{:induction …}` attribute. `Cancel` carries it too, harmlessly.
- **Call order.** `Cancel` before `PrefixesComparable`: "a precondition for this call could not be
  proved" at `Cancel`, related location its `requires a + x == a + y`. The recursive call before
  `Cancel`: the same error at the recursive call, related location
  `requires Enc(code, m1) == Enc(code, m2)`.
- **E098's step inline instead of the helper call.** Writing `assert x == (a + x)[|a|..];` in
  `Unique` instead of calling `Cancel` also verifies, and at this version it verifies even without
  the `PrefixesComparable` call: the solver finds the common first symbol through that slice term.
  That is luck, not a proof plan. Keep the call; it is the reason the first symbols agree.
- **Non-empty codewords and different symbols.** The spec compares codewords of different
  *symbols* (`i != j`), not different strings, so a repeated codeword is excluded too. Drop the
  non-empty clause and `Unique` is false (`code == [""]`).
- **The guard.** With no `if`, `code[m1[0]]` gives "index out of range". An `if` on `|m1| > 0`
  alone happens to verify: a non-empty `m1` has a non-empty encoding, so `m2` is non-empty too.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a prefix of a concatenation | `assert u <= u + v;` (or `assert u <= w + z;` when `u + v == w + z`) | R1 |
| two prefixes of one string are comparable | one R1 step; the verifier compares lengths itself | R1 |
| "different positions differ" used backwards | nothing: with the terms present, `Q` failing at `i, j` gives `i == j` | R2 |
| a helper lemma call | `L(args);` after the facts its `requires` needs | R3 |
| cancel a common first part | E098's Cancel as a helper: `assert x == (a + x)[\|a\|..];` | R3 |
| induction on two sequences | `if \|p\| > 0 && \|s\| > 0 { L(p[1..], s[1..]); }` inside lemma `L` | R4 |
| make the recursive call required | `lemma {:induction false} L(…)`, also on every helper you add | R4 |
| `Enc` one level | `Enc(code, m) == code[m[0]] + Enc(code, m[1..])` when `\|m\| > 0` (known by itself) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; on a scratch copy outside the repo, `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |
