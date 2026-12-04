# H038 · Bignum schoolbook multiplication: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences, slices `s[..k]`, `s + [v]`, `s[k := v]`, lemma calls, and `{:induction false}` with a
recursive call as the induction hypothesis. From division_is_unique: one nonlinear fact per lemma,
on bare variables, called at the terms you need; for `m > 0` the verifier knows
`x == (x / m) * m + x % m` and `0 <= x % m < m`. **New here:** induction on the position of an
update (a recursive call on the tail), extensionality for `seq(n, f)`, a prefix lemma applied at
a sequence you build, nested loops, and a regrouping lemma for products of function terms.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H038` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on `L` within the resource limit. The statement may well be true: typically it would have to regroup a product of `Value`/`Pow` terms, or derive a nonlinear fact, by itself. The error points at the name, not at a line. To get a line, verify a scratch copy with `--isolate-assertions` added to the command in `guide.dfy`'s HOW TO USE: every assertion, invariant and `ensures` clause is then checked on its own | a lemma on bare variables, called at the terms (R5); or the missing lemma call or slice step |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures` | the recursive call (R1, R2), the extensionality step (R2, R3), or the slice step after a loop (W1) |
| this invariant could not be proved to be maintained by the loop | invariants + guard, then one pass, do not give this invariant again | the lemma call in the body that describes the change (R3, W1), or, on an outer invariant, a missing inner invariant (R4) |
| this loop invariant could not be proved on entry | the invariant is false, or not known, before the first pass | a lemma about the start value (milestone `ValueZeros`) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the called lemma's `requires` is not known | the invariant or lemma that supplies it: often a length restated in an inner loop (R4), `ValueBound` before the product bound, or `ProductFits` before the carry-is-0 lemma |
| index out of range | `s[j]` with `j` not known to be below `\|s\|` | a length invariant (R4) |
| out-parameter 'carry', which is subject to definite-assignment rules, might be uninitialized at this return point | an empty method body never assigns its `nat` result | assign it; here, write the body |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Mul`

Statement: for a base `B >= 2` and two digit sequences `a` and `b` (every entry `< B`), return
`r`, also digits, with `|r| == |a| + |b|` and `Value(r, B) == Value(a, B) * Value(b, B)`. Integers
only. The sequences are **little-endian**: `Value(s, B)` is `s[0] + B * s[1] + B * B * s[2] + …`,
defined by peeling off the first entry, `Value(s, B) == s[0] + B * Value(s[1..], B)`, with
`Value([], B) == 0`. `Pow(b, e)` is `b` to the power `e` (`Pow(b, 0) == 1`). `Value` and `Digits`
are ghost, so code cannot compute them; the code works on the digits. Schoolbook multiplication
with **deferred carries**: add each product `a[i] * b[j]` into entry `i + j` of a sequence `c` of
`|a| + |b|` zeros. The entries of `c` may grow past `B`; only `Value(c, B)` matters. Then one carry
pass (milestone `Normalize`) turns `c` into digits, using `t % B` (the digit) and `t / B` (the
carry). Dafny's `/` and `%` are Euclidean: for a divisor `m > 0`, `x % m` is in `0 .. m - 1` even
for negative `x` (`-7 / 3 == -3`, `-7 % 3 == 2`; C gives `-2` and `-1`). Here every value is a
`nat` and the divisor is `B >= 2`. GIVEN, already proved: `MulLe`, `ValuePrefix`
(`Value(s[..i+1], B) == Value(s[..i], B) + s[i] * Pow(B, i)`) and `ValueBound`
(`Value(s, B) < Pow(B, |s|)` for digits).

### Updating one entry

**R1 · induction on the position of an update: a recursive call on the tail
(`R1_replace(s[1..], k - 1, v);`)** changes the **context**: the lemma's `ensures` for the tail becomes known. Replacing entry `k > 0` of `s` is
replacing entry `k - 1` of `s[1..]`, and the verifier sees that by itself (the probe): the update
and the slice agree element by element without a step. What it lacks is the fact about the tail's
`Total`; with `{:induction false}` only the recursive call supplies it. Placeholders:
`Total(s)`, the sum of the entries, peeling off the first one like `Value`; replacing entry `k` by
`v` changes the sum by `v - s[k]`.

| Experiment | Verifier |
|---|---|
| probe `assert s[k := v][1..] == s[1..][k - 1 := v];` | ✓ known |
| off R1 `R1_replace(s[1..], k - 1, v);` | ✗ postcondition `ensures Total(s[k := v]) == Total(s) - s[k] + v` |

Milestone `ValueUpdate` is an induction of this shape, with `Value` and a weight `Pow(B, k)`.
Milestone `PowAdd` is an induction on the first exponent with one recursive call and nothing else.

### A sequence of zeros

**R2 · `assert seq(n, f)[1..] == seq(n - 1, f);`** changes the **context**. A sequence built by
`seq(n, i => e)` is known entry by entry, but its tail is not known to be the shorter built
sequence: they are different terms until the assert compares them element by element
(extensionality). Only then does the recursive call's `ensures`, about `seq(n - 1, f)`, say
anything about `Total(seq(n, f)[1..])`. Unlike R1, the step is needed here. Placeholders: a
sequence of `n` threes, whose `Total` is `3 * n`.

| Experiment | Verifier |
|---|---|
| off R2 `assert seq(n, _ => 3)[1..] == seq(n - 1, _ => 3);` | ✗ postcondition `ensures Total(seq(n, _ => 3)) == 3 * n` |
| off R2 `R2_const(n - 1);` | ✗ postcondition `ensures Total(seq(n, _ => 3)) == 3 * n` |

Milestone `ValueZeros` is the same induction for zeros. `Mul` calls it once, before the loops, so
that `Value(c, B) == 0` is known when the outer invariant is first checked.

### Appending one entry

**R3 · a prefix lemma at a sequence you build (`TotalPrefix(s + [d], |s|);`)** changes the
**context**: the lemma's `ensures` about `(s + [d])[..|s| + 1]` and `(s + [d])[..|s|]` becomes
known. The verifier sees by itself that the shorter slice is `s` (the probe), but not that the
longer one is `s + [d]` itself; the extensionality assert closes that. So a lemma about prefixes
also gives "append one entry", with no induction of your own. Placeholders: `TotalPrefix`, the
guide's prefix lemma for `Total`, proved there the way the GIVEN `ValuePrefix` is proved for
`Value`; any `s` and `d`.

| Experiment | Verifier |
|---|---|
| off R3 `TotalPrefix(s + [d], \|s\|);` | ✗ postcondition `ensures Total(s + [d]) == Total(s) + d` |
| probe `assert (s + [d])[..\|s\|] == s;` | ✓ known |
| off R3 `assert (s + [d])[..\|s\| + 1] == s + [d];` | ✗ postcondition `ensures Total(s + [d]) == Total(s) + d` |

`Normalize` appends a digit to `r` on every pass. You can call `ValuePrefix` at the extended `r` in
the body, or prove a separate "push" lemma once; both work.

### Two loops

**R4 · a nested loop** changes the **goal list**: the inner loop has its own invariants, and at its
head they replace everything the verifier knew about the variables the inner loop writes. So the
inner loop restates the facts about them that the outer loop needs (here `|s| == m`: without it,
`s[j]` is out of range and the outer invariant is lost), and its main invariant must turn into the
outer invariant at `i + 1` when `j` reaches the end. Facts about variables the inner loop does not
write survive by themselves. Placeholders: `n` rows of `m` passes; `c` counts the passes, `s` is
written in every pass.

| Experiment | Verifier |
|---|---|
| off R4 `invariant \|s\| == m` | ✗ invariant maintained `invariant \|s\| == m` · ✗ index `s := s[j := s[j] + 1];` |
| off R4 `invariant c == i * m + j` | ✗ invariant maintained `invariant c == i * m` |

In `Mul` the inner loop writes `c`, so it restates `|c| == |a| + |b|` (without it, `ValueUpdate`'s
`requires k < |s|` is not known). Its value invariant is the outer one plus the part of row `i`
done so far: digit `a[i]`, weighted by `Pow(B, i)`, times the value of the first `j` digits of
`b`. At `j = |b|` that part is `a[i] * Pow(B, i) * Value(b, B)`, which `ValuePrefix` on `a` turns
into the outer invariant at `i + 1`.

### Products of big terms

**R5 · a regrouping lemma on bare variables, called at the big terms
(`SwapMiddle(Total(s), Total(u), Total(v), Total(w));`)** changes the **context**: the identity
holds at those terms. Some identities about products of function terms the verifier proves by
itself (the probe multiplies out two sums). Reordering a product of four of them it does not, and
it runs out of resource. The same identity on bare variables verifies with an empty body, and one
call with the terms as arguments supplies it. Placeholders: `SwapMiddle(x, y, z, w)`,
`(x * y) * (z * w) == (x * z) * (y * w)`; four `Total` terms.

| Experiment | Verifier |
|---|---|
| probe `assert (Total(s) + Total(u)) * (Total(v) + Total(w)) == Total(s) * Total(v) + Total(s) * Total(w) + Total(u) * Total(v) + Total(u) * Total(w);` | ✓ known |
| off R5 `SwapMiddle(Total(s), Total(u), Total(v), Total(w));` | ✗ out of resource `lemma R5_regroup` |

`Mul` needs such a lemma three times for regrouping: in the inner body (the new product
`a[i] * b[j]` at weight `Pow(B, i) * Pow(B, j)` joins the row so far), after the inner loop (row
`i` joins the rows before), and in `Normalize` (the digit `t % B` at weight `P` plus the carry
`t / B` at weight `B * P` is `t` at weight `P`). Two more lemmas on bare variables state
inequalities, not identities: the product bound in `ProductFits` and the carry-is-0 lemma at the
end of `Mul` (see *The carry is 0*). The exact grouping is yours: several forms verify. Probe first, one
at a time: in `Mul` the inline `assert` of each identity ran out of resource, and each lemma
verified with an empty body.

### Worked combination

**W1 · R3 + `TotalPrefix` in a loop:** build `r` by appending one entry per pass, with the
invariant "`Total(r)` is twice the `Total` of the part of `s` already scanned". In the body,
append (R3) for `r` and the prefix lemma for `s`, both before the assignment. After the loop, the
invariant at `i = |s|` is about `s[..|s|]`, and one extensionality step makes that `s`.

| Experiment | Verifier |
|---|---|
| off W1 `R3_append(r, 2 * s[i]);` | ✗ invariant maintained `invariant Total(r) == 2 * Total(s[..i])` |
| off W1 `TotalPrefix(s, i);` | ✗ invariant maintained `invariant Total(r) == 2 * Total(s[..i])` |
| probe `assert Total(r) == 2 * Total(s[..\|s\|]);` | ✓ known |
| off W1 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures Total(r) == 2 * Total(s)` |

`Normalize` is this loop plus a carry: its invariant adds `carry * Pow(B, i)` to the value of `r`.
`Mul` needs the slice step three times: for `b` after the inner loop, for `a` after the outer loop,
and for `c` at the end of `Normalize`.

### The carry is 0

After `Normalize`, `Value(r, B) + carry * Pow(B, |a| + |b|) == Value(a, B) * Value(b, B)`. Two
facts make `carry` 0, and each is its own lemma.

1. **The product fits** (milestone `ProductFits`): `Value(a, B) * Value(b, B) < Pow(B, |a| + |b|)`.
   Its body: `ValueBound` on `a` and on `b`, `PowAdd` for `|a| + |b|`, and a product bound
   `0 <= x < X && 0 <= y < Y ==> x * y < X * Y` as a lemma on bare variables (empty body). In
   `ProductFits`: without `ValueBound` on `a` or on `b`, "a precondition for this call could not
   be proved" at the product bound; without `PowAdd` or the product bound, "Verification out of
   resource (ProductFits)".
2. **A multiple that is too big is zero**: `R + k * P == V && V < P ==> k == 0` for `nat`s. This
   is nonlinear (`k >= 1` gives `k * P >= P`), and the verifier does **not** find it inside
   `Mul`: without it, "Verification out of resource (Mul)". As a lemma on bare `nat` variables it
   verifies with an empty body (`if k > 0 { MulLe(1, k, P); }` also works); call it at
   `Value(r, B)`, `carry`, `Pow(B, |c|)`, `Value(a, B) * Value(b, B)`.

Without the `ProductFits` call, the second lemma's call fails instead: "a precondition for this
call could not be proved" (its `V < P`). The out-of-resource error for a missing step 2 has no
line; with `--isolate-assertions` it points at the `Value(r, B) == Value(a, B) * Value(b, B)` part
of `Mul`'s `ensures`. That flag can also report a clause that verifies without it (measured on a
learner's `Normalize`), so use it only to locate an error that the plain run already gives.

## Traps

- **"Out of resource" is the expected first error in this topic.** It does not mean the statement
  is false: the verifier gave up. In `Mul` it is what you see without `ValueUpdate`, without
  `PowAdd` in the inner body, without the inner regrouping lemma, without the slice step for
  `a`, or without the carry-is-0 lemma. The fix is one nonlinear fact per lemma (R5), a case
  split, or a regrouping `assert`; here inline asserts of the regroupings were not enough, and
  lemmas on bare variables were. The error has no line: add `--isolate-assertions` to a scratch
  run to find the clause.
- **`Mul` is one large proof, so its out-of-resource results move.** A call one version of the
  proof needs, another may not: this solution verifies without the outer regrouping lemma, and
  an earlier version with the bound calls inline in `Mul` ran out of resource without it. An
  extra call to a lemma on bare variables is harmless; keep it. Putting a group of facts into a
  lemma of its own (as `ProductFits` does) gives that group its own resource budget.
- **Euclidean, not truncating.** `-7 % 3 == 2` and `-7 / 3 == -3` in Dafny; C, Java and Rust give
  `-1` and `-2`. Nothing here is negative, so no sign split is needed.
- **A positive divisor in every `requires`.** `Normalize` has `requires B >= 2`, and a lemma of
  yours about `t % B` and `t / B` needs `B >= 2` (or `B > 0`) in its `requires` too; without it,
  `t % B` is itself an error ("possible division by zero").
- **Call `ValueUpdate` before the update.** Its `ensures` relates `c` and `c[i + j := …]`. Called
  after `c := c[i + j := …]`, it talks about the new `c` and one more update, and the inner value
  invariant is "not maintained".
- **The inner loop must restate `|c| == |a| + |b|`.** Without it: "a precondition for this call
  could not be proved" at `ValueUpdate`, and the outer length invariant is not maintained (R4).
- **Declare `c` as `seq<nat>`.** `var c := seq(|a| + |b|, _ => 0);` without the type gives
  "Verification out of resource (Mul)"; `var c: seq<nat> := seq(|a| + |b|, _ => 0);` works.
- **`{:induction false}` on the recursive GIVEN lemmas (`ValuePrefix`, `ValueBound`) and the
  recursive milestones (`ValueUpdate`, `ValueZeros`, `PowAdd`).** Dafny does not try induction on
  them by itself, so a recursive call in the body is the only induction hypothesis (R1, R2). The
  milestones are optional: change or delete them, and drop the attribute if you like.
- **`Value` is ghost.** `r := [Value(a, B)];` is rejected before verification ("a call to a ghost
  function is allowed only in specification contexts"). `var v := Value(a, B);` is accepted, but
  only because Dafny then makes `v` ghost, so code still cannot use it. Code works on digits.
- **The spec does not force schoolbook.** Any method returning `|a| + |b|` digits with the right
  value passes, for example converting to an integer and back, which needs its own conversion
  proofs plus `ValueBound`. The GOAL suggests the column-and-carry algorithm because its
  invariants are the lesson.
- **More than one proof works.** The regrouping lemmas can be grouped differently, "append a
  digit" can be its own lemma or a `ValuePrefix` call (R3), and the inner invariant can be written
  in another order of factors.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the position of an update | `if k > 0 { L(s[1..], k - 1, …); }` (the tail relation is known) | R1 |
| unfold a function over `seq(n, f)` | `assert seq(n, f)[1..] == seq(n - 1, f);`, then the recursive call | R2 |
| `F(s + [d])` from a prefix lemma | `P(s + [d], \|s\|); assert (s + [d])[..\|s\| + 1] == s + [d];` | R3 |
| an inner loop that writes `c` | restate `invariant \|c\| == …` in it | R4 |
| inner invariant of a nested loop | at `j` = end it must be the outer invariant at `i + 1` | R4 |
| regroup a product of `Value`/`Pow` terms | `lemma L(x, y, …) ensures … {}` on bare variables, `L(Value(..), Pow(..), …);` | R5 |
| a loop that appends, with a prefix invariant | the append lemma for `r` and the prefix lemma for the input, both before the assignment | W1 |
| turn `s[..\|s\|]` into `s` after a loop | `assert s[..\|s\|] == s;` | W1 |
| Value of `c[k := c[k] + x]` | milestone `ValueUpdate`, called before the update | R1 |
| the product fits in `\|a\| + \|b\|` digits | milestone `ProductFits`: `ValueBound` on both, `PowAdd`, a product-bound lemma | R5 |
| a carry is 0 | `lemma CarryZero(R: nat, k: nat, P: nat, V: nat) requires R + k * P == V && V < P ensures k == 0 {}`, called at the terms | R5 |
| locate an out-of-resource error | scratch copy, `dafny verify --isolate-assertions --resource-limit 10000000 --cores 2 <path>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
