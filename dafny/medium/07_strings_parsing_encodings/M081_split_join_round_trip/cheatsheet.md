# M081 · Split on a separator: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices `s[..k]`. A `string` is a `seq<char>`, so everything about sequences applies.
**New here:** a list of strings (`seq<string>`), `x !in t` on a string, a function with a
`requires` that recurses from the back, and the loop invariant "closed fields plus the open field
give the text read so far".

**Words.** A **separator** `sep` is a character that marks where one **field** ends and the next
begins. `Join(parts, sep)` puts `sep` *between* neighbouring fields, never at the ends:
`Join(["a", "", "b"], ',') == "a,,b"`. So `k` fields give `k - 1` separators, a list of one field
is joined to that field itself, and an empty list has no join at all (`Join` requires
`|parts| > 0`). The **closed** fields are those already ended by a separator; the **open** field
is the one still being read.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M081` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`; for `A && B` the related location marks the half that failed | the invariant that carries the missing fact through the loop (R1, R2, R4), or the missing final close |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | another invariant that the pass needs (here: the open field is free of `sep`, R1) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | check it at the start values (`parts == []`, `cur == ""`, `i == 0`) |
| function precondition could not be proved (+ related location: the function's `requires`) | a function is applied, here inside an `ensures` or invariant, where its `requires` is not known | apply it only to arguments that meet the `requires` (R3): a list with one more string at the back is never empty (W1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| type of right argument to + (string) must agree with the result type (seq<string>) | `parts + cur` adds a string to a list of strings: rejected before verification | `parts + [cur]`: a list of one string (R2) |

---

## Part 1 · `Split`

Statement: return the fields of `s`, the pieces between the separators, so that `Join` of them is
`s` again and none of them contains `sep`. Empty fields are kept, so `Split("", ',')` is `[""]`
and `Split(",", ',')` is `["", ""]`. The two `ensures` fix the result completely: each `sep` in `s`
must be a boundary between fields, since no field may hold it, and each boundary is a `sep`. No
proof steps are needed; the three invariants are the work.

### Strings without a character

**R1 · `x !in t`** changes the **context**: it is the same fact as "no position of `t` holds `x`"
(`forall k :: 0 <= k < |t| ==> t[k] != x`), and the verifier converts between the two forms by
itself. `""` has it, and appending a character other than `x` keeps it. So a loop that appends only
characters that differ from `x` keeps the invariant `x !in t`. Placeholders: `s t: string`,
`x: char`; R1 keeps the characters of `s` that are not `x`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant x !in t` | ✗ postcondition `ensures x !in t` |
| probe `assert x !in [s[i]];` | ✗ unknown |
| probe `assert x !in t + [s[i]];` | ✓ known |
| probe `assert forall k :: 0 <= k < \|t\| ==> t[k] != x;` | ✓ known |

The first probe sits before the `if`, the second inside `if s[i] != x`: only the test makes the new
character safe. In `Split`, the open field grows by exactly the characters that are not `sep`.

### A list of strings

**R2 · `seq<string>` and `ws + [w]`** changes the **context**: `ws + [w]` has *one* more element,
the string `w`, and the elements of `ws` keep their positions. The brackets matter: `ws + w` adds
a string to a list of strings and does not type-check. So "every string in the list has property
`P`" (`forall k :: 0 <= k < |ws| ==> P(ws[k])`) is an invariant that appending a string with `P`
keeps. Placeholders: `ws: seq<string>`, the one-character strings `[s[i]]`, `P(w)` is `x !in w`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall k :: 0 <= k < \|ws\| ==> x !in ws[k]` | ✗ postcondition `ensures forall k :: 0 <= k < \|ws\| ==> x !in ws[k]` |
| probe `assert (ws + ["ab"])[\|ws\|] == "ab";` | ✓ known |
| probe `assert \|ws + ["ab"]\| == \|ws\| + 2;` | ✗ unknown |

The last probe is the point: `ws + ["ab"]` is one string longer, not two characters longer.

### A function that needs a non-empty list

**R3 · a function with `requires |ws| > 0`** changes the **goal list**: every application
`Widest(e)`, in code, in an `ensures` or in an invariant, must know `|e| > 0` there. A list with one
more string at the back, `ws + [w]`, is non-empty with no help. A function that peels off the last
element (as `Join` does) unfolds one level at `ws + [w]` by itself: `Widest(ws + [w])` is computed
from `Widest(ws)` and `w`. It does not unfold all the way down to `ws[0]`. Placeholders:
`ws: seq<string>`, `w: string`, `Widest(ws)` is the length of the longest string in a non-empty
`ws`, with base case the list of one string.

| Experiment | Verifier |
|---|---|
| off R3 `requires \|ws\| > 0` | ✗ precondition `ensures Widest(ws + [w]) >= Widest(ws)` · ✗ postcondition `ensures Widest(ws + [w]) >= Widest(ws)` |
| probe `assert Widest(ws + [w]) >= \|w\|;` | ✓ known |
| probe `assert Widest([w]) == \|w\|;` | ✓ known |
| probe `assert Widest(ws + [w]) >= \|ws[0]\|;` | ✗ unknown |

Without the `requires`, `Widest(ws)` in the `ensures` may be applied to `[]`: that is the
"function precondition could not be proved" error, reported at the application with a related
location at `Widest`'s `requires`. `Widest(ws + [w])` next to it is fine.

### Closed pieces and the open piece

**R4 · the invariant "closed pieces, then the open piece, give the part read so far"** changes the
**goal list**. A loop that cuts `s` into pieces keeps the closed pieces in a list and the piece it
is still building in a string `cur`. Each pass appends one character to `cur`, and may close `cur`
(append it to the list and restart it at `""`); neither changes the closed pieces followed by `cur`
except by the new character. After the loop the open piece must still be closed. Placeholders:
`ws: seq<string>`, `cur: string`; `Concat(ws)` is the strings of `ws` one after another, with
nothing in between (`Concat([]) == ""`); R4 cuts `s` into pieces of two characters, the last
possibly shorter.

| Experiment | Verifier |
|---|---|
| off R4 `invariant Concat(ws) + cur == s[..i]` | ✗ postcondition `ensures Concat(ws) == s` |
| probe `assert Concat(ws) + cur == s;` | ✓ known |
| probe `assert Concat(ws + [cur]) == Concat(ws) + cur;` | ✓ known |

R4 closes its last piece only when it is non-empty, and `Concat` puts nothing between pieces, so
the open piece can stay outside the list in R4's invariant. W1 changes both.

### Worked combination

**W1 · R3 + R4:** cut `s` into pieces of two characters as R4 does, but close the open piece after
the loop even when it is empty, so the result is never `[]`, and promise
`ensures |ws| > 0 && Widest(ws) <= 2`. The invariant applies `Widest` to the closed pieces *with*
the open piece, `Widest(ws + [cur]) <= 2`: that list is never empty (R3), and at the start it is
`[""]`. `Widest(ws)` alone is not even well-formed before the first pass, where `ws == []`. In the
body `Widest(ws + [cur])` unfolds one level by itself, so no step is needed; a second invariant
`|cur| < 2` leaves room for the next character. After the loop the invariant, with the open piece
closed, is the `ensures`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant Widest(ws + [cur]) <= 2` | ✗ postcondition `ensures \|ws\| > 0 && Widest(ws) <= 2` |
| probe `assert Widest(ws) <= 2;` | ✗ precondition `assert Widest(ws) <= 2;` · ✗ assertion `assert Widest(ws) <= 2;` |
| probe `assert Widest(ws + [cur]) <= 2;` | ✓ known |
| off W1 `ws := ws + [cur];` | ✗ postcondition `ensures \|ws\| > 0 && Widest(ws) <= 2` |

The first probe sits at the top of the loop body: `ws` may still be `[]` there, so Dafny reports
both the application and the assertion. The second sits after the loop, before the final close.
Without the final close only the `|ws| > 0` half fails (the related location is under `>`): the
loop never closes a piece when `|s| < 2`. The exercise has both of W1's features: `Join` needs a
non-empty list, and a trailing empty field is still a field.

## Traps

- **`Join` needs a non-empty list.** An invariant that applies `Join` to `parts` alone fails before
  the first pass, where `parts == []`: "function precondition could not be proved" (related
  location `requires |parts| > 0`) and "could not be proved on entry". The open field always
  exists, so it belongs in the list that `Join` sees.
- **Close the open field after the loop, even when it is empty.** `"a,"` has the fields `"a"` and
  `""`, and `""` has the single field `""`. Without the final close, or with it guarded by
  `|cur| > 0`, two postcondition errors appear on the first `ensures`: one at `|parts| > 0`, one at
  `Join(parts, sep) == s`.
- **Which half of `A && B`?** For `ensures |parts| > 0 && Join(parts, sep) == s` Dafny reports each
  half separately, with the related location under `>` or under `==`. Read the caret.
- **Brackets.** `parts + cur` is rejected before verification: "type of right argument to +
  (string) must agree with the result type (seq<string>)". `cur + s[i]` is rejected too, but none
  of the five errors is on that line: Dafny then takes `cur` to be a `char`. Three errors read
  "type of right argument to + (seq<char>) must agree with the result type (seq<string>)", at
  each `parts + [cur]` (the `Join` invariant, the close in the body, the close after the loop),
  and two read "RHS (of type string) not assignable to LHS (of type char)", at `var cur := "";`
  and `cur := "";`. Append a one-element sequence: `parts + [cur]`, `cur + [s[i]]`.
- **The open field's invariant is easy to forget.** Without `sep !in cur`, closing `cur` breaks the
  closed-fields invariant: "this invariant could not be proved to be maintained by the loop" on it,
  and a postcondition error on the second `ensures`.
- **`[]` vs `[""]`.** `[]` is the empty list of strings; `[""]` is a list of one empty string, and
  `Join([""], sep) == ""`. Split of the empty string is `[""]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "no position holds `x`" | `x !in t` (same as `forall k :: 0 <= k < \|t\| ==> t[k] != x`) | R1 |
| append one character / one string | `t + [c]`, `ws + [w]` (brackets: one element) | R1, R2 |
| the empty string, the empty list of strings | `""`, `[]` (`[""]` is a list of one string) | R2 |
| "every string in the list has `P`" | `invariant forall k :: 0 <= k < \|ws\| ==> P(ws[k])` | R2 |
| apply a function that requires a non-empty list | give it `ws + [w]`, which is never empty | R3 |
| unfold a back-recursive function on `ws + [w]` | nothing: it unfolds one level by itself | R3 |
| closed pieces + the open piece | `invariant F(closed) + cur == s[..i]` | R4 |
| the same when `F` needs a non-empty list | `invariant F(closed + [cur]) …`: the open piece is inside the list | W1 |
| finish a cut-into-pieces loop | close the open piece once more after the loop; always, when an empty last piece counts | R4, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; on a scratch copy outside the repo run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` (`tools/check-file` only takes files inside a problem folder) | |
