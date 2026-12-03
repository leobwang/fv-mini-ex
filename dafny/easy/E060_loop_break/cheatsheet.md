# E060 · First negative with break: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with `invariant`s, `if`,
sequences `s` with length `|s|` and elements `s[i]`, `nat`, `%` (remainder). **New here:** `break`,
which leaves the innermost loop at once, and what the verifier knows after a loop that has two
exits.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E060` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again; in a search loop, usually the pass stepped past the element it was looking for | leave with `break` before stepping on (R1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | after the loop, one of the two exits (guard false, or a `break`) does not give that `ensures` | an invariant for the guard-false exit; the right test before the `break` for the other |
| index out of range | `s[i]` with `i` not known to be in `0 .. \|s\| - 1`: after the loop, or in an invariant without `i <= \|s\|` | read `s[i]` only where `i < \|s\|` is known (in the body, or under `i < \|s\| ==>`) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| (resolution) a non-labeled 'break' statement is allowed only in loops | `break` outside any `while`/`for` | move it into the loop body; the whole file stops verifying until this is fixed |

---

## Part 1 · `FirstNeg`

Statement: return `i`, the index of the first negative element of `s`, or `|s|` if there is none:
`i <= |s|`, every `s[k]` with `k < i` is `>= 0`, and if `i < |s|` then `s[i] < 0`.

### Leaving a loop early

**R1 · `break`** inside `while g invariant J { … }` leaves the loop at once. It changes the
**context** after the loop. A loop without `break` ends only when the guard `g` is false, so
afterwards the verifier knows `J && !g`. With a `break` it knows "`J && !g`, **or** the state at a
`break`". At a `break` the verifier knows what held there: `J` and `g` from the top of that pass,
plus the `if` condition that led to the `break`. The invariant is **not** checked again at a
`break`, and nothing is proved there; the code after the loop (here, the `ensures`) must hold on
both exits. Placeholders: `n: nat` with `n >= 2`, the result `d` (the smallest factor of `n`: the
least `d >= 2` with `n % d == 0`), guard `d < n`, invariants `2 <= d <= n` and
`forall k :: 2 <= k < d ==> n % k != 0`.

| Experiment | Verifier |
|---|---|
| probe `assert d < n;` | ✓ known |
| probe `d := 0;` | ✗ postcondition `ensures 2 <= d <= n && n % d == 0` |
| off R1 `break;` | ✗ invariant maintained `invariant forall k :: 2 <= k < d ==> n % k != 0` |
| probe `assert d == n \|\| n % d == 0;` | ✓ known |
| probe `assert d == n;` | ✗ unknown |
| probe `assert n % d == 0;` | ✓ known |

Inside the `if`, the guard `d < n` is still known. The probe `d := 0;` just before the `break`
breaks the invariant `2 <= d`, yet the error is on the postcondition, not on the invariant: at a
`break` the invariant is not checked, and what the loop leaves behind goes straight to the code
after it. Without the `break`, the pass steps past the factor it found, so "no factor below `d`" is
not maintained. After the loop the verifier knows the two exits as a disjunction (`d == n` from the
guard-false exit, `n % d == 0` from the `break`), but not which one was taken. `n % d == 0` is
known on both: on the guard-false exit `d == n`, and `n % n == 0`.

### Worked combinations

**W1 · R1 on a sequence:** the first index `j` where two sequences `a` and `b` of the same length
differ, or `|a|` if they are equal. Guard `j < |a|`, so `a[j]` and `b[j]` are in range in the body.
Two invariants: `j` stays in range, and the elements before `j` agree. In the body, test first and
`break` at a difference; only then step `j`. After the loop: `j == |a|` (guard false) or
`a[j] != b[j]` (broke).

| Experiment | Verifier |
|---|---|
| off W1 `invariant j <= \|a\|` | ✗ postcondition `ensures j <= \|a\|` · ✗ index `invariant forall k :: 0 <= k < j ==> a[k] == b[k]` · ✗ index `invariant forall k :: 0 <= k < j ==> a[k] == b[k]` |
| off W1 `invariant forall k :: 0 <= k < j ==> a[k] == b[k]` | ✗ postcondition `ensures forall k :: 0 <= k < j ==> a[k] == b[k]` |
| off W1 `if a[j] != b[j] { break; }` | ✗ invariant maintained `invariant forall k :: 0 <= k < j ==> a[k] == b[k]` |
| probe `assert j == \|a\| \|\| a[j] != b[j];` | ✓ known |
| probe `assert a[j] != b[j];` | ✗ assertion `assert a[j] != b[j];` · ✗ index `assert a[j] != b[j];` · ✗ index `assert a[j] != b[j];` |

Without `j <= |a|`, the guard-false exit gives only `j >= |a|`, so the first `ensures` fails, and
`a[k]`, `b[k]` in the other invariant are not known to be in range (one error for each). After the
loop, `a[j]` alone is out of range on the guard-false exit; the disjunction, read left to right,
reaches `a[j]` only when `j != |a|`, which with `j <= |a|` puts `j` in range.

The exercise is W1 with one sequence: the guard `i < |s|`, the range invariant, a "nothing
negative so far" invariant, and a `break` at the first negative element (R1).

## Traps

- **Break before you step.** Test `s[i]` and `break` first, then `i := i + 1`. Stepping first skips
  the element you found (the "nothing negative so far" invariant is not maintained) and reads
  `s[i]` at `i == |s|` (index out of range).
- **Invariants are not checked at a `break`.** Whatever holds at the `break` goes straight to the
  code after the loop. A wrong `break` shows up as a postcondition error, not an invariant error.
- **The checker cannot force `break`.** The short-circuit guard `while i < |s| && s[i] >= 0` with
  the same two invariants and the body `i := i + 1;` also verifies: after that loop the verifier
  knows `!(i < |s| && s[i] >= 0)`, the same two exits written in the guard. The exercise asks for
  `break` because the topics use it (topic 16's order-matching sweep stops with `break` once the
  order is filled); the guide's probes and H3 show it.
- **The second `ensures` is an implication.** On the guard-false exit `i == |s|`, so
  `i < |s| ==> s[i] < 0` holds with nothing to check; there is no out-of-range read in it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| leave a loop at once | `if c { break; }` in the loop body | R1 |
| what holds after a loop with a `break` | `J && !g`, or what held at the `break` (`J`, `g`, the `if` condition) | R1 |
| keep `s[i]` in range in the body | guard `i < \|s\|` | W1 |
| keep `i` in range after the loop | `invariant i <= \|s\|` | W1 |
| "nothing found before `i`" | `invariant forall k :: 0 <= k < i ==> …` | W1 |
| a result index that may be "none" | return `\|s\|`, and state `i < \|s\| ==> …` | W1 |
| the same search without `break` | `while i < \|s\| && s[i] >= 0` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
