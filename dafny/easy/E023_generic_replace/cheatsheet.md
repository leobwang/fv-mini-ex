# E023 · Generic replace: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, functions, `requires`/`ensures`, `if`, sequences `seq<T>` with
`|s|` (length), `s[i]`, `+` (concatenation), `x in s` and `x !in s` (`x` is not an element of `s`). **New here:** type parameters with
`(==)`, recursion on a sequence through its head `s[0]` and tail `s[1..]`, and `ensures` on a
recursive function.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E023` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the function's result does not satisfy that `ensures` for some input | look at the case of the `if … then … else` the error points to, and fix the value built there |
| index out of range | `s[i]` (or `s[1..]`) with `i` not known to be in range: often `s[0]` on a sequence that may be empty | test for the empty sequence first (R2), or a length `ensures` above (R3) |
| cannot prove termination; try supplying a decreases clause | a recursive call is not on a smaller argument | recurse on the tail `s[1..]`, not on `s` |
| == can only be applied to expressions of types that support equality (got T) | a resolution error, before any verification: `T` was declared without `(==)` | declare the type parameter as `T(==)` (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Replace`

Statement: for any element type `T` with `==`, return a sequence of the same length as `s` whose
element `i` is `y` where `s[i] == x`, and `s[i]` everywhere else.

### Comparing values of a generic type

**R1 · a type parameter `<T(==)>`** changes the **context**. Inside the declaration `T` stands for
any type, and `(==)` promises that `T` supports `==` and `!=`, so two values of type `T` can be
compared (`if r == x`). Without `(==)` a comparison is rejected before verification, with "== can
only be applied to expressions of types that support equality". In each branch of the comparison the
verifier knows its outcome, as for any `if`. A caller instantiates `T`: the call
`var r := R1_pick(1, 2, 3);` has `T = int`. The step is the comparison that `(==)` permits; the
`(==)` error itself is a resolution error, so it cannot be toggled as an experiment (delete `(==)`
from the signature to see it). Placeholders: `a b x: T`, the result `r`.

| Experiment | Verifier |
|---|---|
| off R1 `if r == x { r := b; }` | ✗ postcondition `ensures r == x ==> a == x && b == x` |
| probe `assert r == a \|\| r == b;` | ✓ known |
| probe `assert r != x;` | ✗ unknown |

The failing probe is right: when `a`, `b` and `x` are all equal, `r == x` at the end, and the
`ensures` allows exactly that case.

### Recursion on the tail

**R2 · `if |s| == 0 then … else … s[0] … s[1..]`** changes the **context**. In the `else` branch the
verifier knows `|s| != 0`, so the head `s[0]` is in range, and the tail `s[1..]` (every element but
the first) is defined, with `|s[1..]| == |s| - 1`. The recursive call on the tail has a shorter
argument, so Dafny proves termination by itself. Without the empty case, `s[0]` is out of range on
the empty sequence. Placeholders: `s: seq<int>`, the function `R2_Sum(s)` = the sum of `s`.

| Experiment | Verifier |
|---|---|
| probe `assert \|s\| > 0;` | ✗ unknown |
| off R2 `if \|s\| == 0 then 0 else` | ✗ index `s[0] + R2_Sum(s[1..])` |
| probe `assert \|s[1..]\| == \|s\| - 1;` | ✓ known |
| probe `assert s == [s[0]] + s[1..];` | ✓ known |

The first probe sits before the `if`, the other two in the `else` branch: the test is what makes
`s[0]` legal. The last probe says the head and the tail together give back `s`.

### Postconditions of a recursive function

**R3 · `ensures` on a function** changes the **goal list**: the body must make every `ensures` true,
for every input. While proving them the verifier knows the `ensures` of every call in the body, the
recursive call on the tail included. So a recursive function's `ensures` are proved by induction
with no extra work: the `ensures` for `s[1..]` are the induction hypothesis. The `ensures` are also
checked in order, each assuming the ones above it, so an `ensures` that indexes into the result
needs a length `ensures` above it. Placeholders: `s: seq<int>`, `R3_Rev(s)` = `s` reversed.

| Experiment | Verifier |
|---|---|
| off R3 `ensures \|R3_Rev(s)\| == \|s\|` | ✗ index `R3_Rev(s)[i] == s[\|s\| - 1 - i]` · ✗ postcondition `R3_Rev(s)[i] == s[\|s\| - 1 - i]` |
| probe `assert \|R3_Rev(s[1..])\| == \|s\| - 1;` | ✓ known |

Without the length `ensures`, both checks of the second one fail: `R3_Rev(s)[i]` might be out of
range (index), and the body no longer proves it, because the recursive call's length is unknown
(postcondition). The probe shows the recursive call's `ensures` at work inside the body.

### Worked combination

**W1 · R2 + R1 + R3:** remove every copy of `x` from `s`, for any `T(==)`. The empty case (R2); then
compare the head with `x` (R1) and drop it when equal, or prepend it as the one-element sequence
`[s[0]]`. Both `ensures` come from the recursive call's (R3).

| Experiment | Verifier |
|---|---|
| off W1 `if \|s\| == 0 then [] else` | ✗ index `if s[0] == x then W1_Remove(s[1..], x) else` |
| off W1 `if s[0] == x then W1_Remove(s[1..], x) else` | ✗ postcondition `ensures x !in W1_Remove(s, x)` |
| probe `assert s[0] != x;` | ✓ known |

Without the comparison every head is kept, so `x` can stay in the result. The probe, in the last
case, shows that the failed comparison is known there.

The exercise has the same three cases' shape, with the head replaced instead of dropped, so its
result keeps the length of `s`.

## Traps

- **`(==)` is part of the signature.** Comparing two values of a type parameter needs `T(==)`;
  without it the error is a resolution error, reported before any verification. The exercise's
  signature already has it.
- **The empty case comes first.** `s[0]` and `s[1..]` need `|s| > 0`; the `if |s| == 0` test is what
  supplies it in the `else` branch.
- **Recurse on `s[1..]`, never on `s`.** The call on `s` gives "cannot prove termination".
- **The head goes in front.** `Replace(s[1..], x, y) + [h]` has the right length but puts the
  elements in the wrong order (the sequence rotated by one): a postcondition error on the
  `forall i` ensures.
- **`[e]` is a sequence, `e` is an element.** `+` joins two sequences, so prepend `[h]`, not `h`.
  Writing `h + Replace(…)` is a type error ("type of right argument to + (`seq<T>`) must agree with
  the result type (T)"), reported before verification.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function for every element type with `==` | `function F<T(==)>(s: seq<T>, x: T): seq<T>` | R1 |
| compare two values of a type parameter | `if a == x then … else …` (needs `T(==)`) | R1 |
| the empty case of a recursion on a sequence | `if \|s\| == 0 then [] else …` | R2 |
| head and tail of a non-empty sequence | `s[0]` and `s[1..]`, with `\|s[1..]\| == \|s\| - 1` | R2 |
| prepend one element | `[h] + t` | W1 |
| induction for a recursive function's `ensures` | nothing: the recursive call's `ensures` are known in the body | R3 |
| index into the result in an `ensures` | a length `ensures` above it | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
