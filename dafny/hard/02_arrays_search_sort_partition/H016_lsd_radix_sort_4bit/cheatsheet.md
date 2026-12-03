# H016 · LSD radix sort on 4-bit keys: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
datatypes and `match`, sequences, slices `s[..k]`, concatenation `s + t`, the
`forall x | P(x) ensures Q(x) { … }` statement; from M020: a ghost function that peels off the
last element and its unfold step `assert s[..i + 1][..i] == s[..i];`; from H010: `multiset(s)`
(the elements of `s` with their counts, ignoring order; `multiset(r) == multiset(s)` says `r` is a
permutation of `s`), splitting it with `assert s == u + v;`, and the all-pairs `Sorted`.
**New here:** one loop that fills several filter accumulators, induction lemmas with an explicit
recursive call, bridging facts about positions and facts about members, `forall` statements that
mention membership terms, a case split across the seam of a concatenation, moving a fact across
a multiset equation, and a proof built as a chain of small lemmas.

**Modeling (topic 02):** keys are unbounded `int` (no overflow). `Sorted` is the all-pairs form
(any two positions `i < j` are in order). A sort's spec states sorted AND a permutation
(`multiset(r) == multiset(a[..])`). Here the first `ensures`, `r == Pass(Pass(a[..], Lo), Hi)`,
makes the proof go through `Pass`: a sequence has only one sorted permutation, so a different
sort returns the same value, but meeting this `ensures` would also take `RadixCorrect` and a
uniqueness-of-sorted-permutations lemma. Radix sort is the fixed small instance:
keys in `[0, 16)` (4 bits) with two base-4 digits, frozen as `datatype Digit = Lo | Hi` and
`Dig`. The algorithm's characteristic step is frozen with its own contract: `DistributePass`,
`r == Pass(s, d)`. `Bucket` and `Pass` are ghost, so code cannot call them.

The objects in the exercise. **LSD** (least significant digit first) radix sort sorts by the low
digit, then by the high digit. `Dig(Lo, x) = x % 4` and `Dig(Hi, x) = x / 4`, so
`x == 4 * Dig(Hi, x) + Dig(Lo, x)`. `Bucket(s, d, h)` keeps the elements of `s` whose digit `d`
is `h`, in their order in `s`: a **stable** filter. `Pass(s, d)` is the four buckets `h = 0..3`
one after another. `InRange(s)`: every element is in `[0, 16)`, so both digits are in `0..3`.
`SortedBy(s, e)` (outside the spec, for the milestones): any two positions are in order by
digit `e`. Why it works: after the `Lo` pass, `t` is `SortedBy(t, Lo)`. The `Hi` pass is
stable, so each Hi bucket keeps that order; inside one Hi bucket all `x / 4` are equal, so
sorted by `Lo` means sorted. Every key of bucket `h` is below every key of bucket `h + 1`.

How the exercise maps to the guide: `DistributePass` is **R1 with four accumulators**;
`BucketSortedBy` is **W1 mirrored** (ascending, digit `e` instead of `Ones`); `BucketMultiset`
is **W2 with four buckets**; `BucketSorted` is **R4 with base 4, ascending**; `SortedAppend`
is **R5 mirrored**, and `GlueBuckets` is **W3 with four buckets**; `RadixCorrect` uses **R6**.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H016` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call or an `assert` that supplies the missing fact (R2, R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | the unfold step first in the body (R1), or a branch that the body is missing |
| possible violation of postcondition of forall statement | the body of a `forall … ensures Q { … }` does not prove `Q` for an arbitrary bound value | mention the terms a fact needs (R4), split the cases (R5), or move a fact across a multiset (R6) |
| assertion might not hold | the asserted fact is not known there | the lemma call that supplies it (W1: the membership lemma) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` | prove it first (W3: the membership facts; RadixCorrect: `InRange(t)`) |
| a call to a ghost function is allowed only in specification contexts | compiled code calls `Bucket` or `Pass` | compute the value with accumulators (R1) |
| non-ghost variable cannot be assigned a value that depends on a ghost | `r :\| r == Pass(s, d);` in code | the same |
| Verification out of resource (`L`) | the verifier gave up on `L` within the limit | split `L` into smaller lemmas and call them (Traps) |

---

## Part 1 · `DistributePass`

Statement: return `Pass(s, d)`, the four buckets of `s` by digit `d`, one after another. The code
must compute it: `Bucket` and `Pass` are ghost. One scan of `s`, with four accumulators.

**R1 · one loop, one accumulator per filter** changes the **goal list**. Each accumulator gets
its own invariant, "the filter of the part already scanned", and each invariant is proved again
for `s[..i + 1]`. One unfold step serves all of them (M020's step): after
`assert s[..i + 1][..i] == s[..i];`, every `Side(s[..i + 1], _)` unfolds to `Side(s[..i], _)`
plus the new element or nothing. After the loop, `assert s[..|s|] == s;` turns the invariants
at `i = |s|` into facts about `s`. Placeholders: `s: seq<int>`, the filter `Side(s, b)` (the
elements with `(x < 0) == b`, in order), the accumulators `n` (negatives) and `p` (the rest).

| Experiment | Verifier |
|---|---|
| off R1 `invariant p == Side(s[..i], false)` | ✗ postcondition `ensures n == Side(s, true) && p == Side(s, false)` |
| probe `assert Side(s[..i + 1], true) == Side(s[..i], true) + (if s[i] < 0 then [s[i]] else []);` | ✗ unknown |
| off R1 `assert s[..i + 1][..i] == s[..i];` | ✗ invariant maintained `invariant n == Side(s[..i], true)` · ✗ invariant maintained `invariant p == Side(s[..i], false)` |
| off R1 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures n == Side(s, true) && p == Side(s, false)` |

The probe is the unfolding itself. Before the step it is unknown; the step makes it known for
both accumulators at once. The exercise has four accumulators and four invariants. Its digit `k`
picks the accumulator with `if k == 0 … else if k == 3 { … }`, and no plain `else` (Traps).

## Part 2 · `RadixSort` and its milestones

Statement: return `Pass(Pass(a[..], Lo), Hi)`, and prove it `Sorted` and a permutation of `a`. The
code is two `DistributePass` calls. Their contract gives the first `ensures`. The other two are
facts about the ghost `Pass`, so they come from the milestone `RadixCorrect`, which is built from
the other milestones and three helpers of your own (`BucketMultiset`, `PassSortedBy`,
`SortedAppend`).

### Induction on a filter

**R2 · a recursive lemma call on `s[..|s| - 1]`** changes the **context**: the lemma's
`ensures` for the shorter sequence (the induction hypothesis) becomes known. The guide's lemmas
carry `{:induction false}`, which turns off the induction Dafny does by itself, so the call is
needed there. In the exercise only `BucketSorted` carries it (Traps). The other milestones have
no attribute: Dafny adds the hypothesis by itself. That is why the given `BucketMem` has an
empty body. Write the recursive calls anyway; they make the induction visible. Placeholders: `s: seq<int>`, `b: bool`; the lemma says every member of
`Side(s, b)` is a member of `s` with the right sign.

| Experiment | Verifier |
|---|---|
| off R2 `R2_mem(s[..\|s\| - 1], b);` | ✗ postcondition `ensures forall x :: x in Side(s, b) ==> x in s && (x < 0) == b` |

### Positions and members

**R3 · an order fact over the members of a sequence** (`assert forall x :: x in t ==> K(x) …;`)
changes the **context**. An order predicate (`DownOnes`, the exercise's `SortedBy`) talks about
positions: `t[p]`. A membership lemma (R2, `BucketMem`) talks about members: `x in t ==> x in u`.
The verifier does not chain "position `p` of `t`, so a member of `t`, so a member of `u`, so a
position of `u`" by itself. State the order fact for every member of `t`, the sequence whose
positions the goal is about. The verifier proves that assert from the membership hop, and the
goal from the assert. Placeholders: `s` nonempty and `DownOnes(s)` (`Ones(x) = x % 10`, the last
digits never go up), `t` with `DownOnes(t)` whose members are members of `s[..|s| - 1]`; the goal
appends the last element of `s` to `t`.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: 0 <= k < \|t\| ==> Ones(t[k]) >= Ones(s[\|s\| - 1]);` | ✗ unknown |
| probe `assert forall x :: x in s[..\|s\| - 1] ==> Ones(x) >= Ones(s[\|s\| - 1]);` | ✓ known |
| off R3 `assert forall x :: x in t ==> Ones(x) >= Ones(s[\|s\| - 1]);` | ✗ postcondition `ensures DownOnes(t + [s[\|s\| - 1]])` |

The first probe is the same fact over positions of `t`: unknown. The second is the fact over the
members of `s[..|s| - 1]`: known, but not enough for the goal on its own. The step states it
over the members of `t`.

**R4 · a `forall p, q | 0 <= p < q < |b| ensures … { … }` statement that mentions `b[p] in b`**
changes the **context** inside its body. A fact over members, `forall x :: x in b ==> …`, is
used only at terms `t in b` already in the proof, and the order predicate gives only `b[p]` and
`b[q]`. Mentioning `b[p] in b && b[q] in b` makes the member fact apply to them. Digit
arithmetic with a literal base needs no step: `x == 10 * (x / 10) + x % 10` is known.
Placeholders: `b` with `DownOnes(b)` and every member's `x / 10` equal to `h`; the goal `Down(b)`
(descending, any two positions).

| Experiment | Verifier |
|---|---|
| probe `assert b[p] == 10 * (b[p] / 10) + Ones(b[p]);` | ✓ known |
| probe `assert b[p] / 10 == h;` | ✗ unknown |
| off R4 `assert b[p] in b && b[q] in b;` | ✗ forall postcondition `forall p, q \| 0 <= p < q < \|b\| ensures b[p] >= b[q] {` |

The second probe is the member fact at `b[p]`: unknown until the membership term is mentioned.
In the exercise (`BucketSorted`) the base is 4, the order ascending, and the member fact comes
from `BucketMem(t, Hi, h)`.

**R5 · a case split across the seam** changes the **goal**: for `c = a + b`, the pairs `p < q`
fall in `a`, in `b`, or across the seam. The first two follow from `Down(a)` and `Down(b)` with
no step. A pair across the seam needs the cross fact, used at `c[p] in a` and `c[q] in b`, which
are true only there: `if p < |a| <= q { assert c[p] in a && c[q] in b; }`. Placeholders:
`a b: seq<int>`, both `Down`, every member of `a` `>=` every member of `b`.

| Experiment | Verifier |
|---|---|
| probe `assert c[p] in a;` | ✗ unknown |
| off R5 `if p < \|a\| <= q { assert c[p] in a && c[q] in b; }` | ✗ forall postcondition `forall p, q \| 0 <= p < q < \|c\| ensures c[p] >= c[q] {` |

The probe fails because `p` may lie in `b`: the assert belongs inside the case.

**R6 · `assert t[i] in multiset(s);`** changes the **context**. From
`multiset(t) == multiset(s)`, a fact about the elements of `s` reaches `t[i]` only when `t[i]` is
shown to be in `multiset(s)`; then it is in `s`, at some position where the fact holds.
`t[i] in multiset(t)` is known by itself; the step moves it across the equation. Placeholders:
`s t: seq<int>` with equal multisets, every element of `s` negative.

| Experiment | Verifier |
|---|---|
| probe `assert t[i] in multiset(t);` | ✓ known |
| off R6 `assert t[i] in multiset(s);` | ✗ forall postcondition `forall i \| 0 <= i < \|t\| ensures t[i] < 0 {` |

In the exercise this gives `InRange(Pass(s, Lo))` from `PassMultiset(s, Lo)`, which the second
pass's `PassMultiset(t, Hi)` requires.

### Worked combinations

**W1 · R2 + R3:** a stable filter keeps an order. If `s` is `DownOnes`, so is `Side(s, b)`. With
`s' = s[..|s| - 1]`: the induction hypothesis on `s'` (R2), the membership lemma on `s'`, and the
order fact over the members of `Side(s', b)` (R3). `Side(s, b)` is `Side(s', b)` plus maybe the
last element, so these three cover every pair.

| Experiment | Verifier |
|---|---|
| off W1 `W1_stable(s', b);` | ✗ postcondition `ensures DownOnes(Side(s, b))` |
| off W1 `R2_mem(s', b);` | ✗ assertion `assert forall x :: x in Side(s', b) ==> Ones(x) >= Ones(s[\|s\| - 1]);` |
| off W1 `assert forall x :: x in Side(s', b) ==> Ones(x) >= Ones(s[\|s\| - 1]);` | ✗ postcondition `ensures DownOnes(Side(s, b))` |

Without the membership lemma the bridge itself fails: it is proved from the hop "member of the
filter, so member of `s'`". `BucketSortedBy` is W1 mirrored, with `BucketMem` for `R2_mem`.

**W2 · R2 + H010's split step:** the two sides together hold every element of `s` once,
`multiset(Side(s, true)) + multiset(Side(s, false)) == multiset(s)`. The induction hypothesis on
`s'`, then `assert s == s' + [s[|s| - 1]];` splits `multiset(s)`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_parts(s');` | ✗ postcondition `ensures multiset(Side(s, true)) + multiset(Side(s, false)) == multiset(s)` |
| off W2 `assert s == s' + [s[\|s\| - 1]];` | ✗ postcondition `ensures multiset(Side(s, true)) + multiset(Side(s, false)) == multiset(s)` |

`BucketMultiset` is W2 with four buckets. It needs a `requires` that every digit is in `0..3`:
an element whose digit is 4 or more is in no bucket. `PassMultiset` is then one call, since
`multiset(u + v) == multiset(u) + multiset(v)` is known.

**W3 · R2 + R5:** glue the two sides, non-negatives first (each `>= 0`, so above every
negative). The membership lemma gives every member's sign; R5 glues.

| Experiment | Verifier |
|---|---|
| off W3 `R2_mem(s, false);` | ✗ precondition `R5_append(Side(s, false), Side(s, true));` |
| off W3 `R2_mem(s, true);` | ✗ precondition `R5_append(Side(s, false), Side(s, true));` |
| off W3 `R5_append(Side(s, false), Side(s, true));` | ✗ postcondition `ensures Down(Side(s, false) + Side(s, true))` |

`GlueBuckets` is W3 with four buckets: `BucketMem` on each, then `SortedAppend` three times,
`b0` and `b1`, then `b0 + b1` and `b2`, then `b0 + b1 + b2` and `b3`.

## Traps

- **No plain `else` in `DistributePass`.** It has no `InRange` requires, so with `d == Hi` a key
  such as `20` or `-3` has a digit outside `0..3`, and `Bucket` drops that element. A final
  `else { b3 := b3 + [s[i]]; }` fails with "this invariant could not be proved to be maintained
  by the loop" on the `b3` invariant only. End the chain with `else if k == 3 { … }`.
- **`Bucket` and `Pass` are ghost.** `r := Pass(s, d);` is rejected before verification ("a
  call to a ghost function is allowed only in specification contexts"), and
  `r :| r == Pass(s, d);` too ("non-ghost variable cannot be assigned a value that depends on a
  ghost"). So the problem needs no `BANNED:` line.
- **A compiled copy of `Bucket` skips the scan.** A non-ghost copy `BucketC` with the same body,
  plus an empty-body lemma `BucketC(s, d, h) == Bucket(s, d, h)` (Dafny's automatic induction
  proves it), makes `DistributePass` verify as four recursive scans. It is correct, but it is
  not the one-scan step the exercise is about, and the spec cannot require one scan. Write the
  loop.
- **Positions versus members** (R3). `SortedBy` and `Sorted` talk about positions, `BucketMem`
  about members. The bridge in `BucketSortedBy` states the order fact over the members of
  `Bucket(s', d, h)`; without it, "a postcondition could not be proved". In the guide's R3, the
  same fact over the members of `s[..|s| - 1]` is known and still does not give the goal.
- **Name the key.** The guide's key is the function `Ones(x)`, not `x % 10` written inline: with
  `x % 10` inline in `DownOnes` and in the asserts, R3 and W1 fail with "a postcondition could
  not be proved", whatever their steps. The exercise's key is the function `Dig(e, x)`, so this
  does not arise there; keep it that way in your own helpers.
- **Keep `RadixCorrect` a list of lemma calls.** It is near the resource limit. Calling
  `BucketMultiset` directly for both passes, instead of `PassMultiset`, verifies at your check's
  limit (10M) but gives "Verification out of resource (RadixCorrect)" at 5M, the limit the
  reference solution is held to. A new fact goes into its own lemma.
- **`BucketSorted` carries `{:induction false}`; the other milestones do not.** Without the
  attribute, Dafny's own induction on `t` re-proves stability inside `BucketSorted`: the
  `BucketSortedBy(t, Hi, Lo, h)` call, and the whole `BucketSortedBy` milestone with it, could
  be deleted and the solution would still verify, skipping R3 and W1. With the attribute,
  deleting that call gives "possible violation of postcondition of forall statement" at the
  `forall`. Keep it if you rewrite the lemma. Elsewhere Dafny adds the induction hypothesis by
  itself, so in `BucketSortedBy` and `BucketMultiset` deleting the recursive call still
  verifies. Write those calls anyway: they are the proof's logic, and they do not depend on what
  Dafny guesses. The guide's induction lemmas carry the attribute so that their recursive call
  is a visible step.
- **`InRange(Pass(s, Lo))` is not automatic.** The second pass's `PassMultiset(t, Hi)` requires
  it. Without the R6 `forall` it fails with "a precondition for this call could not be proved".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| several filters in one scan | one accumulator and one invariant `b == F(s[..i])` each; first in the body `assert s[..i + 1][..i] == s[..i];` | R1 |
| invariants at `i = \|s\|` as facts about `s` | `assert s[..\|s\|] == s;` after the loop | R1 |
| the induction hypothesis | `if \|s\| > 0 { L(s[..\|s\| - 1]); … }` | R2 |
| members of a filter are members of the input | given `BucketMem(s, d, h)` (empty body: automatic induction) | R2 |
| an order fact over positions, used through members | `assert forall x :: x in t ==> K(x) <= …;` over the sequence the goal indexes | R3 |
| a member fact at `b[i]` inside a pairwise goal | `forall i, j \| 0 <= i < j < \|b\| ensures b[i] <= b[j] { assert b[i] in b && b[j] in b; }` | R4 |
| `x == 4 * (x / 4) + x % 4` | known with a literal base | R4 |
| `Sorted(a + b)` | `forall` over pairs with `if i < \|a\| <= j { assert c[i] in a && c[j] in b; }` | R5 |
| a fact about `s` at `t[i]`, given equal multisets | `assert t[i] in multiset(s);` | R6 |
| a stable filter keeps an order | IH call, membership lemma, member-form bridge | W1 |
| the filters together hold `s` | IH call, `assert s == s' + [s[\|s\| - 1]];` | W2 |
| sorted buckets glued in order | membership lemmas, then the append lemma per seam | W3 |
| stay under the resource limit | one fact per lemma; the top lemma is a list of calls | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
