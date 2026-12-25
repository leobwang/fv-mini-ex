# E044 · Horner's rule: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `ensures`, `for i := lo to hi` loops with `invariant` (E007),
sequences, and recursive functions. A polynomial with coefficients `c[0], c[1], …` has the value
`c[0] + c[1]·x + c[2]·x² + …` at `x`; the spec function `Eval` computes it as
`c[0] + x · Eval(c[1..], x)`, peeling off the first coefficient. **New here:** the downward loop
`for i := hi downto lo`, and an invariant about a suffix `s[i..]` (the elements of `s` from index
`i` on).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E044` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loop does not imply that `ensures` | an invariant that, at `i = lo`, gives the `ensures` |
| this loop invariant could not be proved on entry | the invariant is false at `i = hi`, before the first pass | fix the start value, or the invariant at `i = hi` (for `downto`, the start is the top) |
| this invariant could not be proved to be maintained by the loop | invariant at the head, then one pass of the body, do not give the invariant again | fix the body, or the invariant (in a `downto` body, `i` is already one less than at the head) |
| lower bound must not exceed upper bound | `for i := hi downto lo` needs `lo <= hi`, and the verifier cannot show it | choose bounds with `lo <= hi` always (`\|c\|`, not `\|c\| - 1`, when `c` may be empty) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Horner`

Statement: return `r == Eval(c, x)`, the value of the polynomial with coefficients `c` at `x`,
computed by one loop from the highest coefficient down (Horner's rule:
`c[0] + x·(c[1] + x·(c[2] + …))`).

### The downward loop

**R1 · `for i := hi downto lo` with `invariant J`** changes the **goal list**. `i` takes
`hi - 1, hi - 2, …, lo`: the body never sees `i == hi`. At the loop head the indices processed so
far are `i .. hi - 1`: none when `i == hi` (before the first pass), all of `lo .. hi - 1` when
`i == lo` (at the exit). The verifier knows
`lo <= i < hi` in the body and `lo <= i <= hi` at the loop head by itself. It proves `J` at
`i = hi`, proves that one pass keeps `J`, and proves the code after the loop from `J` at `i = lo`.
In the body, `i` has **already** been decreased: the head's `J` speaks about `i + 1`.
Placeholders: `n: nat`, the counter `cnt` (passes done).

| Experiment | Verifier |
|---|---|
| off R1 `invariant cnt == n - i` | ✗ postcondition `ensures cnt == n` |
| probe `invariant cnt == i` | ✗ invariant on entry `invariant cnt == i` |
| probe `invariant i <= n` | ✓ known |
| probe `assert 0 <= i < n;` | ✓ known |
| probe `assert cnt == n - i;` | ✗ unknown |
| probe `assert cnt == n - (i + 1);` | ✓ known |

The last two probes are the point of R1: at the loop head `cnt == n - i`, but on entry to the body
`i` has moved down by one, so there the same fact reads `cnt == n - (i + 1)`.

### Suffixes

**R2 · the suffix `s[i..]` in an invariant** changes the **goal list** as any invariant does. The
verifier knows the facts about suffixes by itself: `s[0..] == s`, `s[|s|..] == []`, and for
`i < |s|` the suffix `s[i..]` starts with `s[i]` and its rest is `s[i + 1..]`. So a function that
peels off the **first** element (`CountEven` in the guide, `Eval` in the exercise) unfolds on
`s[i..]` with no extra step, unlike a function that peels off the last element, used on a prefix
`s[..i]`. Here the invariant says: what is counted so far plus what the suffix still holds is the total.
Placeholders: `s: seq<int>`, the count `k`, `CountEven(s)` = the number of even elements of `s`.

| Experiment | Verifier |
|---|---|
| probe `assert s[0..] == s;` | ✓ known |
| off R2 `invariant k + CountEven(s[i..]) == CountEven(s)` | ✗ postcondition `ensures k == CountEven(s)` |
| probe `assert CountEven(s[i..]) == (if s[i] % 2 == 0 then 1 else 0) + CountEven(s[i + 1..]);` | ✓ known |
| probe `assert s[\|s\|..] == [];` | ✓ known |

### Worked combinations

**W1 · R1 + R2:** count the even elements of `s` from the right. Going down, the part already
processed at the loop head is the suffix `s[i..]`, so `k` can be `CountEven` of it: true at
`i = |s|` (the empty suffix), kept by one pass (`CountEven` unfolds on `s[i..]`, R2), and at
`i = 0` the suffix is all of `s`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant k == CountEven(s[i..])` | ✗ postcondition `ensures k == CountEven(s)` |
| probe `invariant k == CountEven(s[..i])` | ✗ invariant on entry `invariant k == CountEven(s[..i])` · ✗ invariant maintained `invariant k == CountEven(s[..i])` |

The prefix `s[..i]` is the part **not** yet processed by a downward loop, so an invariant about it
is false at the start, and one pass does not keep it either.

The exercise is W1 with `Eval` for `CountEven`: a downward loop (R1), an invariant about the
processed suffix (R2), and a body that puts `c[i]` in front of it.

## Traps

- **`Eval` is ghost** (for the specification only). `r := Eval(c, x);` is rejected before
  verification: "a call to a ghost function is allowed only in specification contexts". The
  `ensures` and the invariants may use it.
- **`hi` is excluded, and it is the start.** `for i := |c| downto 0` visits `|c| - 1, …, 0`.
  `for i := |c| - 1 downto 0` skips the top coefficient, and fails with "lower bound must not exceed
  upper bound" when `c` may be empty.
- **In the body, `i` is already one less than at the loop head.** A fact about `i` at the head is a
  fact about `i + 1` in the body (R1's probes).
- **A downward loop has processed a suffix, not a prefix.** An invariant about `c[..i]` is false
  on entry; a forward loop with the suffix invariant fails both on entry and when maintained.
- **Order of the update.** Prepending `c[i]` to a suffix of value `r` gives `c[i] + x * r`
  (`r * x + c[i]` is the same). `r + c[i] * x` is not: "this invariant could not be proved to be
  maintained by the loop".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop downward over `hi - 1 … lo` | `for i := hi downto lo invariant … { … }` | R1 |
| a loop over every index of `s`, top first | `for i := \|s\| downto 0` | R1 |
| what was done before the head's `i` (downward) | an invariant in terms of `i`; in the body it reads with `i + 1` | R1 |
| the elements of `s` from `i` on | `s[i..]`; `s[0..] == s`, `s[\|s\|..] == []` are known | R2 |
| unfold a first-element recursive function on `s[i..]` | nothing: it unfolds by itself for `i < \|s\|` | R2 |
| "r is the value of the processed part" (downward) | `invariant r == F(s[i..])`, start value `F([])` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
