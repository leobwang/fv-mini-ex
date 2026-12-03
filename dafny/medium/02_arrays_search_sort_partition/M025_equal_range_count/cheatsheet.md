# M025 · Equal range and multiplicity: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
arrays, sequences `s` with length `|s|` and slices `s[i..j]`, `a[..]` (the sequence of `a`'s
elements); the insertion point by a scan (E081). **New here:** the multiplicity `multiset(s)[x]`,
splitting a sequence so that its multiset splits, a lemma by induction on a sequence, and relating
the results of two calls of the same method.

**Modeling (topic 02):** integers are unbounded `int` (no overflow); arrays are `array<int>`.
`Sorted(s)` is the all-pairs form, `s[p] <= s[q]` for every `p < q`. An insertion-point spec
states both sides, everything below `i` is `< key` and everything from `i` on is `>= key`, so `i`
is unique and there is no `-1` "not found". How often a value occurs is its multiplicity in the
multiset of the elements, `multiset(a[..])[key]`; an absent key has multiplicity 0 and an empty
run `lo == hi`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M025` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the step that supplies the missing fact: a split (R2), a lemma call (R3), an order step (R4) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the callee's `requires` is not known; here `0 <= i <= j <= \|s\|` with `p <= q` missing | the order step before the call (R4) |
| upper bound below lower bound or above length of array | a slice `s[i..j]` where `i <= j <= \|s\|` is not known; here `a[lo..hi]` before `lo <= hi` | the order step first (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` whose predicate the verifier cannot show to have a solution | compute the values (two calls), do not pick them |

---

## Part 1 · `LowerBound`

Statement: the insertion point of `key` in the sorted array `a`, with exactly E081's contract
(`FirstAtLeast` there): `0 <= i <= a.Length`, every `a[k]` with `k < i` is `< key`, every `a[k]`
with `k >= i` is `>= key`. Paste E081's scan. The guide's `FirstAtMost` is the same loop on a
non-increasing array (E081's W1); E081's R1–R3 explain the guard, the exit and the sorted
precondition. A binary search with M023's half-open window meets the same contract. There are
no new entries for this part.

## Part 2 · `EqualRange`

Statement: return `lo` and `hi` with `0 <= lo <= hi <= a.Length`, every element before `lo`
`< key`, every element in `[lo, hi)` `== key`, every element from `hi` on `> key`, and
`hi - lo == multiset(a[..])[key]`: the run's length is how often `key` occurs. `lo` is the
insertion point of `key` and `hi` that of `key + 1`.

### Counting

**R1 · `multiset(s)[x]`** (the multiplicity of `x` in `s`: how many positions hold `x`) changes
the **context** with no step. It is a `nat`. The verifier evaluates it on literals, knows it is 0
when no element is `x` (`x in s` exactly when `multiset(s)[x] > 0`), and knows it is at most
`|s|`. What it does not know is how it changes when `s` is cut into pieces: that needs R2.
Placeholders: `s: seq<int>` with no element equal to `x`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset([7, 7, 3])[7] == 2;` | ✓ known |
| probe `assert multiset(s)[x] == 0;` | ✓ known |
| probe `assert (x + 1 in s) == (multiset(s)[x + 1] > 0);` | ✓ known |
| probe `assert multiset(s)[x + 1] <= \|s\|;` | ✓ known |
| probe `assert \|s\| > 0 ==> multiset(s[1..])[x + 1] <= multiset(s)[x + 1];` | ✗ unknown |

The second probe is why the outer pieces of the exercise, `a[..lo]` (all `< key`) and `a[hi..]`
(all `> key`), count 0 with no step. The last probe is true, but it relates two different
sequences, and the verifier does not cut `s` by itself.

**R2 · `assert s == s[..i] + s[i..j] + s[j..];`** changes the **context**. The verifier knows
`multiset(u + v) == multiset(u) + multiset(v)`, but only for a sequence *written* as `u + v`. The
assert (extensionality, element by element) writes `s` that way. Afterwards the multiset of `s`,
and so every multiplicity `multiset(s)[x]`, is the sum over the three pieces. The slices need
`0 <= i <= j <= |s|`. Placeholders: `s: seq<int>`, `i`, `j` with `0 <= i <= j <= |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(s[..i] + s[i..])[0] == multiset(s[..i])[0] + multiset(s[i..])[0];` | ✓ known |
| probe `assert multiset(s) == multiset(s[..i]) + multiset(s[i..]);` | ✗ unknown |
| off R2 `assert s == s[..i] + s[i..j] + s[j..];` | ✗ postcondition `ensures multiset(s) == multiset(s[..i]) + multiset(s[i..j]) + multiset(s[j..])` |

The two probes are the point of R2: the same split is known on `s[..i] + s[i..]` and unknown on
`s`, until the assert says they are equal.

**R3 · a lemma by induction on a sequence** (a recursive call on `s[..|s| - 1]`) changes the
**context** inside the lemma: the call adds the lemma's own `ensures` for the shorter sequence `t`
(the induction hypothesis). Then R2's step, written for `t + [last element]`, says what the last
element adds. Both are needed: Dafny's automatic induction does not find this proof with an empty
body, and it does not split `s` by itself. Placeholders: `s: seq<int>` whose elements are all `x`
or `y`, `x != y`; the statement is `multiset(s)[x] + multiset(s)[y] == |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(s)[x] == multiset(t)[x] + (if s[\|s\| - 1] == x then 1 else 0);` | ✗ unknown |
| off R3 `assert s == t + [s[\|s\| - 1]];` | ✗ postcondition `ensures multiset(s)[x] + multiset(s)[y] == \|s\|` |
| off R3 `R3_two(t, x, y);` | ✗ postcondition `ensures multiset(s)[x] + multiset(s)[y] == \|s\|` |

The probe sits before the split: what the last element adds is unknown until R3's first step.
The exercise's lemma is R3 with one value instead of two: if every element is `v`, then
`multiset(s)[v] == |s|`.

### Two calls

**R4 · two calls of the same method** change the **context**: after `p := M(..); q := M(..);`
the verifier knows each call's `ensures` about its own result, and nothing that relates `p` and
`q`. To get `p <= q`, argue by contradiction at one element: if `q < p`, then `b[q]` is left of
`p` (so `b[q] > x`) and from `q` on (so `b[q] <= x - 1`). Naming `b[q]` in an assert makes the
verifier instantiate both `forall`s there. On integers, "`<= x`" and "not `<= x - 1`" leave only
`x`, so the elements between the two results need no step. Placeholders: `b: array<int>` with
`Down(b[..])` (non-increasing, all pairs), the guide's `FirstAtMost(b, x)` (E081's W1: the first
index whose element is `<= x`).

| Experiment | Verifier |
|---|---|
| probe `assert p <= q;` | ✗ unknown |
| off R4 `if q < p { assert b[q] <= x - 1; }` | ✗ postcondition `ensures p <= q` |
| probe `assert forall k :: p <= k < q ==> b[k] == x;` | ✓ known |

### Worked combination

**W1 · R1–R4:** on a non-increasing array `b`, the band `[p, q)` of elements equal to `x` or
`x - 1`, and how many there are. Two calls, `p` for "`<= x`" and `q` for "`<= x - 2`", then the
order step (R4). Split `b[..]` at `p` and `q` (here through R2's lemma, whose `requires` needs
`p <= q`). Outside the band neither value occurs, so those pieces count 0 (R1). Inside, every
element is `x` or `x - 1`, and R3's lemma counts them.

| Experiment | Verifier |
|---|---|
| off W1 `if q < p { assert b[q] <= x - 2; }` | ✗ precondition `requires 0 <= i <= j <= \|s\|` |
| off W1 `R2_split(b[..], p, q);` | ✗ postcondition `ensures multiset(b[..])[x] + multiset(b[..])[x - 1] == q - p` |
| probe `assert multiset(b[..p])[x] == 0;` | ✓ known |
| off W1 `R3_two(b[p..q], x, x - 1);` | ✗ postcondition `ensures multiset(b[..])[x] + multiset(b[..])[x - 1] == q - p` |

The exercise is W1 mirrored: an ascending array (`Sorted`), the insertion points of `key` and
`key + 1` where W1 has `x` and `x - 2`, and one value in the band instead of two. It writes R2's
assert inline, so without the order step the error is the slice bound on `a[lo..hi]` rather than
W1's precondition.

## Traps

- **`lo <= hi` is not automatic.** Each call's `ensures` is about its own result. Without the R4
  step the method fails on `ensures 0 <= lo <= hi <= a.Length`, and the split's slice `a[lo..hi]`
  gives "upper bound below lower bound or above length of array". Put the order step before the
  split.
- **The multiset does not split by itself.** Without the R2 assert, `ensures hi - lo ==
  multiset(a[..])[key]` fails even with the lemma call: the lemma speaks about `a[lo..hi]`, and
  nothing says how that piece relates to `a[..]`.
- **The constant-run count needs induction.** A lemma with an empty body fails, also without any
  attribute: Dafny's automatic induction does not find the proof. It needs both the split of `s`
  into `s[..|s| - 1] + [last]` and the recursive call (R3).
- **The outer pieces need nothing.** `a[..lo]` has only elements `< key` and `a[hi..]` only
  elements `> key`; their multiplicity of `key` is 0 with no step (R1).
- **`key + 1`, not a second search for "first `> key`".** On unbounded integers, `>= key + 1` is
  `> key`, so the second insertion point is a plain `LowerBound` call; no new loop is needed.
- **No shortcut with `:|`.** `lo, hi :| 0 <= lo <= hi <= a.Length && …` fails with "cannot
  establish the existence of LHS values that satisfy the such-that predicate". So does
  `lo := LowerBound(a, key); hi := lo + multiset(a[..])[key];`, which compiles but fails on
  `hi <= a.Length` and on the two `forall` postconditions about `[lo, hi)` and from `hi` on:
  that the run is exactly `multiset(a[..])[key]` long is what the lemma proves.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| how often `x` occurs in `s` | `multiset(s)[x]` (a `nat`; 0 when `x !in s`) | R1 |
| split a multiplicity over pieces | `assert s == s[..i] + s[i..j] + s[j..];` (needs `0 <= i <= j <= \|s\|`) | R2 |
| a fact about every prefix length | a lemma with `if \|s\| > 0 { assert s == t + [s[\|s\| - 1]]; L(t, …); }`, `t := s[..\|s\| - 1]` | R3 |
| relate the results of two calls | `if q < p { assert b[q] …; }`: name the element both `ensures` talk about | R4 |
| the run of `key` in a sorted array | insertion points of `key` and `key + 1`, then order, split, count | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
