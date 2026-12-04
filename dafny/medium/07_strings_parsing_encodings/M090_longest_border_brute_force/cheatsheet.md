# M090 · Borders of a string: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
sequences and slices `s[..k]`, `s[k..]`, `s[a..b]`. A `string` is a `seq<char>`, so everything about
sequences applies. **New here:** slices of a slice (`s[..j][..k]`) rewritten into one slice by
extensionality, comparing a statement about `n + 1` characters with one about `n`, and a downward
search whose invariant says "nothing longer works".

**Words.** A **border** of a string `t` is a string that is both a prefix and a suffix of `t`. The
exercise names it by its length: `IsBorder(t, k)` says `k <= |t|` and `t[..k] == t[|t| - k..]` (the
first `k` characters equal the last `k`). Every `t` has the borders of length `0` (two empty
slices) and `|t|` (`t` itself); a **proper** border is shorter than `t`. Example: `"abab"` has borders
of length 0, 2 and 4, so its longest proper border is `"ab"`; `"abc"` has only 0 and 3. A **window**
is a slice `s[a..b]` of consecutive characters. **KMP** (Knuth–Morris–Pratt) is a string-search
algorithm built on borders; `Extend` is the fact it uses to grow a border by one character.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M090` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`. For `A <==> B` the mark is on the `<==>` and does not say which direction failed; an `ensures A && B` is split, and the mark is on the half that failed | a slice-of-a-slice step (R1, R2), or a missing invariant (R3) |
| Related location: this proposition could not be proved | points into `IsBorder`'s body (or the guide's `Sq`), at the slice equation the verifier could not show | the step that rewrites those slices (R1, R2) |
| index out of range (marked at an `s[j]` inside an invariant) | the verifier cannot show `j < \|s\|` there: the counter bounding `j` has no upper bound in the invariants | add `invariant i <= \|s\|` for an upward counter (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guessed no measure for the loop: the guard has no comparison it can use (`while !IsBorder(s, k)`) | put `k > 0 &&` in the guard, or write `decreases k` |
| out-parameter 'k', which is subject to definite-assignment rules, might be uninitialized at this return point | the stub's empty body never assigns `k` (a `nat` must be assigned) | goes away once the body sets `k` |

---

## Part 1 · `Extend`

Statement: for `0 < k <= i < |s|`, `s[..i + 1]` has a border of length `k` exactly when `s[..i]` has
one of length `k - 1` and `s[k - 1] == s[i]`. Both `IsBorder` terms unfold by themselves, into
equations between slices **of** `s[..i + 1]` and **of** `s[..i]`. The proof rewrites those into
slices of `s` (R1) and then lets the `k`-character equation meet the `(k - 1)`-character one by
writing a `k`-character slice without its last character (R2). Three asserts, no induction, no
case split.

### A prefix of a prefix

**R1 · `assert s[..j][..k] == s[..k];`** changes the **context**. `Sq(s[..j], k)` unfolds to an
equation about slices of `s[..j]`, and the verifier does not rewrite `s[..j][..k]` into `s[..k]`
by itself. The assert makes it compare the two element by element (extensionality); afterwards
the equation is about slices of `s`. Slices of length `0` need no step: any two empty slices are
equal, which is why `IsBorder(s, 0)` is free. Placeholders: `s: string`, `2 * k <= j <= |s|`;
`Sq(t, k)` is "`t` starts with a block of `k` characters written twice".

| Experiment | Verifier |
|---|---|
| probe `assert s[..0] == s[\|s\|..];` | ✓ known |
| probe `assert Sq(s[..j], k) ==> Sq(s, k);` | ✗ unknown |
| off R1 `assert s[..j][..k] == s[..k];` | ✗ postcondition `ensures Sq(s[..j], k) <==> Sq(s, k)` |

In `Extend`, R1 is used twice: once for the prefix side of `IsBorder(s[..i + 1], k)` and once for
`IsBorder(s[..i], k - 1)`. The suffix sides (`s[..i + 1][i + 1 - k..]` and its partner) need no
step.

### A slice without its last character

**R2 · `assert s[a..b + 1][..b - a] == s[a..b];`** changes the **context**. `Spaces(s[a..b + 1])`
unfolds one level to `Spaces(s[a..b + 1][..b - a])` plus the last character's share (the probes
show both pieces are known), but the verifier does not see that the shorter slice is `s[a..b]`. The
assert names it. The same move relates any statement about `n + 1` characters to one about `n`.
Placeholders: `s: string`, `a <= b < |s|`; `Spaces(w)` counts the `' '` characters of `w`, peeling
off the last one.

| Experiment | Verifier |
|---|---|
| probe `assert s[a..b + 1][b - a] == s[b];` | ✓ known |
| probe `assert Spaces(s[a..b + 1]) == Spaces(s[a..b + 1][..b - a]) + (if s[b] == ' ' then 1 else 0);` | ✓ known |
| off R2 `assert s[a..b + 1][..b - a] == s[a..b];` | ✗ postcondition `ensures Spaces(s[a..b + 1]) == Spaces(s[a..b]) + (if s[b] == ' ' then 1 else 0)` |

In `Extend`, after R1 the left side says `s[..k]` equals the window of `k` characters ending at
`s[i]`, and the right side says `s[..k - 1]` equals the window of `k - 1` characters ending at
`s[i - 1]`. The two R1 steps already prove the right-to-left direction (`<==`): from the shorter
equation and `s[k - 1] == s[i]`, the verifier builds the longer one. Only left-to-right (`==>`) needs
the R2 step, to cut the `k`-character equation down to `k - 1` characters: `s[..k]` without its last
character, or the window without its last character. Either one is enough.

---

## Part 2 · `LongestBorder`

Statement: return the length `k` of the longest proper border of a non-empty `s`: `k < |s|`,
`IsBorder(s, k)`, and no length strictly between `k` and `|s|` is a border. `IsBorder` is a compiled
`predicate`, so the code may call it: try `|s| - 1`, `|s| - 2`, … and stop at the first border.

### A search with a "nothing passed works" invariant

**R3 · a search with `invariant forall j :: 0 <= j < i ==> !P(j)`** changes the **goal list**. The
guide's loop runs **upward** and stops at the **first** candidate that works. The invariant says
"nothing passed so far works": it holds at the start (nothing passed yet), and a pass keeps it
because the guard has just said `P(i)` fails. After the loop the negated guard says why it stopped:
the sentinel `|s|` (no candidate worked) or `P(i)`. An upward counter needs its upper bound written
down: without `invariant i <= |s|`, the `s[j]` in the R3 invariant is "index out of range" and
`ensures i <= |s|` fails. Placeholders: `s: string`, `c: char`, `P(j)` is `s[j] == c`; the result is
the first position of `c`, or `|s|`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall j :: 0 <= j < i ==> s[j] != c` | ✗ postcondition `ensures forall j :: 0 <= j < i ==> s[j] != c` |
| probe `assert s[i] != c;` | ✓ known |
| probe `assert i == \|s\| \|\| s[i] == c;` | ✓ known |

`LongestBorder` needs the same construct turned around: the loop runs downward, so the candidates
already passed are the ones **above** the counter, and the invariant must cover exactly those. Two
things change with the direction. A counter that only goes down needs no upper-bound invariant:
Dafny infers that it stays at most its start value (as long as the bound test comes first in the
guard, see Traps). And there is no sentinel: length `0` is always a border (R1's first probe), so the
loop can stop at `k == 0` and the first postcondition still holds.

## Traps

- **`<==>` hides the direction.** Extend's error is marked at the `<==>`. With an empty body neither
  direction holds (each fails on its own). With only the two R1 steps, `<==` verifies and `==>` fails,
  marked at `IsBorder(s[..i], k - 1)` with "this proposition could not be proved" in `IsBorder`'s
  body. To find out which direction is missing, state each one as its own `assert` (or lemma).
- **Restating the goal does not prove it.** `assert IsBorder(s[..i + 1], k) <==> IsBorder(s[..i], k - 1) && s[k - 1] == s[i];`
  as the whole body fails with "assertion might not hold": the verifier needs the slices rewritten,
  not the question asked again.
- **Which third step.** `assert s[..k][..k - 1] == s[..k - 1];` works, and so does the window form
  `assert s[i + 1 - k..i + 1][..k - 1] == s[i + 1 - k..i];`. So does the concatenation
  `assert s[i + 1 - k..i + 1] == s[i + 1 - k..i] + [s[i]];`, which is not a slice of a slice: what
  matters is that the `k`-character window is written as its first `k - 1` characters. Splitting the
  prefix instead, `assert s[..k] == s[..k - 1] + [s[k - 1]];`, is not enough with the two R1 steps:
  the postcondition still fails.
- **Proper means `k < |s|`.** Starting the search at `k := |s|` stops at once (every string is its own
  border), and the postcondition fails on `ensures k < |s| && IsBorder(s, k)`, marked at the `<` of
  `k < |s|`.
- **The guard needs `k > 0`, or a `decreases`.** `while !IsBorder(s, k)` alone gives "cannot prove
  termination; try supplying a decreases clause for the loop". With `decreases k` added it verifies:
  the verifier knows `IsBorder(s, 0)`, so the body never runs at `k == 0` and `k - 1` stays a `nat`.
- **Guard order changes what Dafny infers.** With `while !IsBorder(s, k) && k > 0` the inferred bound
  `k <= |s| - 1` is lost and `ensures k < |s| && IsBorder(s, k)` fails at `k < |s|`. Put `k > 0` first,
  or add `invariant k < |s|`.
- **An upward search also meets the spec.** `k := 0;` then `m` from 1 to `|s| - 1`, setting `k := m`
  whenever `IsBorder(s, m)`, verifies with three invariants (`m <= |s|`; `k < m && IsBorder(s, k)`;
  nothing strictly between `k` and `m` is a border). The card asks for the downward search, which
  needs only the "nothing longer works" one.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a prefix of a prefix as one slice | `assert s[..j][..k] == s[..k];` (needs `k <= j <= \|s\|`) | R1 |
| two empty slices are equal (`IsBorder(t, 0)`) | nothing: known by itself | R1 |
| a slice without its last character | `assert s[a..b + 1][..b - a] == s[a..b];` or `assert s[..k][..k - 1] == s[..k - 1];` | R2 |
| compare an `n + 1`-character equation with an `n`-character one | R1 on every slice of a slice, then one R2 step | R1, R2 |
| the first candidate that works | `i := 0; while i < n && !P(i) { i := i + 1; }` with `invariant i <= n` | R3 |
| "nothing passed so far works" (upward) | `invariant forall j :: 0 <= j < i ==> !P(j)` | R3 |
| a search in the other direction | the same invariant over the candidates already passed, which are now the ones above the counter | R3 |
| an upper bound for a counter that only goes down | nothing: Dafny infers it (keep the bound test first in the guard) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`. To try things outside a problem folder, verify a scratch copy with `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` (`tools/check-file` accepts only problem files) | |
