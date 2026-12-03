# E012 · Rotate left: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the declaration `Rn_…` there. Toggle
its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, functions whose body is one expression (E003),
`requires`/`ensures`. **New here:** sequences `seq<int>` with their length `|s|` and indexing
`s[i]`, slices `s[k..]` / `s[..k]`, concatenation `s + t` and the one-element sequence `[x]`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E012` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the function's body expression does not satisfy that `ensures` | look at the clause named: a wrong length means a missing or extra part; a wrong element means the parts are in the wrong order |
| index out of range | `s[i]` with `i` not known to be in `0 .. \|s\| - 1` | a `requires` that bounds `\|s\|`, or a smaller index |
| lower bound out of range | a slice `s[k..]` with `k` not known to be in `0 .. \|s\|` | a `requires` that bounds `\|s\|` |
| type of right argument to + (int) must agree with the result type (seq\<int\>) | `s + x` with `x` an element, not a sequence | write `s + [x]` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `RotateLeft`

Statement: for a non-empty sequence `s`, return the sequence with the first element moved to the
end: same length, element `i` is `s[i + 1]` for `i < |s| - 1`, and the last element is `s[0]`.

### Indexing and its precondition

**R1 · `s[i]` and `requires`** `s[i]` adds a **goal**: `0 <= i < |s|`, wherever `s[i]` is written,
in a body or in an `ensures`. `requires P` changes the **context**: `P` is known in the body and in
the `ensures` (and every caller must prove it). So `requires |s| > 0` is what makes `s[0]` and
`s[|s| - 1]` legal. Placeholders: `s: seq<int>`, the function `R1_Last` returning the last element.

| Experiment | Verifier |
|---|---|
| off R1 `requires \|s\| > 0` | ✗ index `ensures R1_Last(s) == s[\|s\| - 1]` · ✗ index `s[\|s\| - 1]` |
| probe `assert \|s\| - 1 >= 0;` | ✓ known |

Without the `requires`, both uses of the index fail, the one in the `ensures` as well as the one in
the body. Inside a function body, `assert F; e` is an expression, which is how the probe is written.

### Slices

**R2 · `s[k..]`, `s[..k]`** change the **context**: for `0 <= k <= |s|` the verifier
knows by itself that `|s[k..]| == |s| - k`, `s[k..][i] == s[k + i]`, `|s[..k]| == k`, and
`s[..k] + s[k..] == s`. A slice is a new sequence value; `s` is unchanged (sequences are values, not
objects). `s[k..]` with `k == |s|` is legal and empty. Placeholders: `s: seq<int>`, `k: nat` with
`k <= |s|`, the result `t`.

| Experiment | Verifier |
|---|---|
| probe `assert \|s[..k]\| == k;` | ✓ known |
| probe `assert s[..k] + s[k..] == s;` | ✓ known |
| probe `assert s[k..][0] == s[k];` | ✗ assertion `assert s[k..][0] == s[k];` · ✗ index `assert s[k..][0] == s[k];` |
| off R2 `t := s[k..];` | ✗ postcondition `ensures \|t\| == \|s\| - k` |
| probe `assert k < \|s\| ==> t[0] == s[k];` | ✓ known |

The third probe fails because `k` may equal `|s|`: then `s[k..]` is empty and has no element 0.
The last probe adds the missing case `k < |s|` and passes. Without the step, `t` is still `s`, so
its length is wrong.

### Concatenation

**R3 · `s + t` and `[x]`** change the **context**: the verifier knows `|s + t| == |s| + |t|`,
`(s + t)[i] == s[i]` for `i < |s|` and `(s + t)[i] == t[i - |s|]` for `|s| <= i < |s| + |t|`; and
`|[x]| == 1`, `[x][0] == x`. Both sides of `+` must be sequences: to add one element `x`, write
`[x]`. Placeholders: `s: seq<int>`, `x: int`, the function `R3_Surround` that puts `x` at both ends.

| Experiment | Verifier |
|---|---|
| probe `assert \|[x] + s\| == \|s\| + 1;` | ✓ known |
| probe `assert ([x] + s)[0] == x;` | ✓ known |
| probe `assert ([x] + s)[1] == s[0];` | ✗ index `assert ([x] + s)[1] == s[0];` |
| off R3 `+ [x]` | ✗ postcondition `ensures \|R3_Surround(s, x)\| == \|s\| + 2` |

The failing probe: `s` may be empty, and then neither `([x] + s)[1]` nor `s[0]` exists. Without the
step the body is `[x] + s`, one element short.

### Worked combinations

**W1 · R1 + R2 + R3:** swap the first two elements of `s`. `[a, b]` is the two-element sequence
`[a] + [b]`. `requires |s| >= 2` makes `s[0]`, `s[1]` and `s[2..]` legal; the result is the two
swapped elements followed by the rest, and all three `ensures` follow from R2 and R3.

| Experiment | Verifier |
|---|---|
| probe `assert [s[1], s[0]] == [s[1]] + [s[0]];` | ✓ known |
| off W1 `+ s[2..]` | ✗ postcondition `ensures \|W1_SwapFirstTwo(s)\| == \|s\|` |

The exercise has the same shape: a slice and a one-element sequence joined by `+`, in an order that
puts each element where the `ensures` want it.

## Traps

- **`s + s[0]` is a type error.** `+` joins two sequences; an element must be wrapped: `[s[0]]`.
- **Order matters.** `[s[0]] + s[1..]` is `s` again; it fails the forall `ensures` and the
  last-element `ensures`.
- **Slices need a legal start.** `s[1..]` needs `1 <= |s|`; here the `requires |s| > 0` gives it.
  When `|s| == 1`, `s[1..]` is the empty sequence, which is fine.
- **Only the first failing `ensures` may be reported.** A body with the wrong length reports the
  length `ensures` only; fix it and the next one can appear.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| length of a sequence | `\|s\|` | R1 |
| element i (needs `0 <= i < \|s\|`) | `s[i]` | R1 |
| make an index legal | `requires \|s\| > 0` (or a bigger bound) | R1 |
| drop the first k elements | `s[k..]` (length `\|s\| - k`, element i is `s[k + i]`) | R2 |
| keep the first k elements | `s[..k]` (length `k`) | R2 |
| join two sequences | `s + t` (length `\|s\| + \|t\|`) | R3 |
| a one-element sequence | `[x]` (`[a, b]` for two) | R3 |
| add one element at the end | `s + [x]` | R3, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` (in a function: `assert F; e`) | |
