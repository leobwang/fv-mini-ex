# M067 · Short division of a bignum: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `for` loops with invariants, sequences and slices `s[..k]`,
ghost functions. M020's extensionality step `assert s[..k + 1][..k] == s[..k];`. M060's entries:
what the verifier knows about `/` and `%`, the nonlinear helper `MulLe` called at chosen arguments,
and a case split. **New here:** appending to a sequence in a loop, the bound on a quotient that the
verifier finds by itself (and the product bound it does not), and a step lemma on bare variables
for a loop whose context already holds a quotient bound.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M067` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on `L` within the resource limit. The statement may well be true: typically it would have to find a nonlinear fact (a product of two variables) or a regrouping by itself, or too many such facts are in context at once. The error points at the name of `L`, not at a line | one nonlinear fact per helper lemma, called at the terms you need (R3, R4); keep the helper's `ensures` to exactly what the caller needs |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures` | the missing invariant, call or `assert` |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R2, R4), or a stronger invariant |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the called lemma's `requires` is not known | other arguments, or an invariant that keeps the fact (`r < d`) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a call to a ghost function is allowed only in specification contexts | compiled code (here: a value assigned to `q` or `r`) uses a ghost function such as `Val` | compute digit by digit; keep `Val` in invariants, asserts and lemma arguments |
| out-parameter 'r' … might be uninitialized | a path returns without assigning `r` | assign every out-parameter |

---

## Part 1 · `ShortDiv`

Statement: integers only. A bignum is a `seq<nat>` of digits in base `B >= 2`; `Digits(s, B)` says
every digit is `< B`. `Val(s, B)` reads `s` **big-endian**, most significant digit first:
`Val([]) = 0` and `Val(s + [x]) = Val(s) * B + x`, so `Val([1, 2, 3], 10) = 123`. (The bignum hards
use the little-endian `Value`, least significant digit first.) Divide `a` by a divisor `d` with
`1 <= d <= B` (`d == B` is allowed, although `B` itself is not a digit: in base `B` it is written
`10`), as on paper: for each digit, bring it down, `t = r * B + a[i]`; the quotient
digit is `t / d` and the new remainder is `t % d`. Return the quotient digits `q`, as many as `a`
has, each `< B`, and the last remainder `r < d`, with `Val(q, B) * d + r == Val(a, B)`. Dafny's `/`
and `%` are Euclidean (`-7 / 3 == -3`, `-7 % 3 == 2`, where C gives `-2` and `-1`). Here every
number is a `nat` and `d >= 1`, so they are the usual quotient and remainder: the verifier knows
`t == (t / d) * d + t % d` and `0 <= t % d < d` (M060). The mod toolkit's `MulLe` is GIVEN.

### Building the quotient

**R1 · `q := q + [x]`** changes the **context**: afterwards `|q|` is one more, the old elements are
unchanged and the new last element is `x`. A function that peels off the last element (`SumSq` in
the guide, `Val` in the exercise) unfolds on `q + [x]` with no step, because `(q + [x])[..|q|]` is
`q` by itself. What the verifier does **not** keep across loop iterations is anything about `q`:
its length and a bound on every element so far are invariants, like M020's "every entry written so
far is right". Placeholders: `n: nat`, `c >= 1`, the elements `i % c`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant \|q\| == i` | ✗ postcondition `ensures \|q\| == n` |
| off R1 `invariant forall k :: 0 <= k < \|q\| ==> q[k] < c` | ✗ postcondition `ensures forall k :: 0 <= k < \|q\| ==> q[k] < c` |
| probe `assert (q + [i % c])[..i] == q;` | ✓ known |
| probe `assert SumSq(q + [i % c]) == SumSq(q) + (i % c) * (i % c);` | ✓ known |

In the exercise, `Digits(q, B)` is that element bound with `B` for `c`.

**R2 · `assert s[..k + 1][..k] == s[..k];`** changes the **context** (M020). A slice is not an
append: to unfold `SumSq(a[..i + 1])` one element, the verifier needs "`a[..i + 1]` without its last
element is `a[..i]`", and only this extensionality assert makes it compare the two element by
element. After the loop the invariant holds at `i = |a|`, about `a[..|a|]`; one more step,
`assert a[..|a|] == a;`, makes it a fact about `a`. Placeholders: `a: seq<nat>`, the running sum
`s`.

| Experiment | Verifier |
|---|---|
| probe `assert SumSq(a[..i + 1]) == SumSq(a[..i]) + a[i] * a[i];` | ✗ assertion `assert SumSq(a[..i + 1]) == SumSq(a[..i]) + a[i] * a[i];` |
| off R2 `assert a[..i + 1][..i] == a[..i];` | ✗ invariant maintained `invariant s == SumSq(a[..i])` |
| probe `assert s == SumSq(a[..\|a\|]);` | ✓ known |
| off R2 `assert a[..\|a\|] == a;` | ✗ postcondition `ensures s == SumSq(a)` |

In the exercise the same two steps unfold `Val(a[..i + 1], B)` and finish after the loop. R1 and
R2 together give the value invariant's two sides one digit each: `Val(q + [y], B)` by itself,
`Val(a[..i + 1], B)` after the step.

### The quotient digit is a digit

**R3 · a bound on a quotient** changes the **goal**. The verifier gets `t / k <= b` by itself from
a **product** bound with the divisor `k` as a factor, `t <= k * b`, and `t / k < c` from `t < k * c`.
It does not find the product bound itself when that is a nonlinear fact. Get it from one `MulLe`
call that compares a factor with the divisor. The guide's fact: if `a < k` and `b < c`, the high
part `(a * b) / k` of the product is below `c`. `MulLe(a, k, b)` gives `a * b <= k * b`, and the
verifier does the rest. One call: a second `MulLe` fact in the same lemma makes it give up again.
Placeholders: `a b k c: nat` with `a < k` and `b < c`.

| Experiment | Verifier |
|---|---|
| probe `assert a * b <= k * b;` | ✗ out of resource `lemma R3_quotient_bound` |
| probe `MulLe(b, c, k);` | ✗ out of resource `lemma R3_quotient_bound` |
| off R3 `MulLe(a, k, b);` | ✗ out of resource `lemma R3_quotient_bound` |
| probe `assert (a * b) / k <= b;` | ✓ known |

The first probe asks for the call's fact inline, before the call: out of resource. The second adds
a true but useless call before the step, and the lemma fails although the step is still there. In
the exercise the bound is about `t = r * B + a[i]` with `r < d` and `a[i] < B`: find the product
bound against `d` that gives `t / d < B`. Put the whole division in a helper **method** that returns
the quotient `y` and the remainder `z`, and let its `ensures` say `y < B`, `z < d` and
`y * d + z == r * B + x`. A caller knows only the `ensures`, so the loop then contains no `/` and
no `%` (Traps).

### The value step

**R4 · a step lemma on bare variables** changes the **context** at its call. Write the update
identity with plain parameters for the quotient and the remainder (`y`, `z` in the guide's
`Carry`) and the decomposition as the `requires`, then call it at `t / m` and `t % m`. Its
`requires` there is the decomposition `t == (t / m) * m + t % m` the verifier already knows (M060).
The step matters only in a loop whose context already holds other nonlinear facts. The guide's
loop keeps `u * SumSq(a[..i])` as `h` whole units of `m` plus a remainder `w < m`. Like the
exercise's loop, it also holds a quotient bound: R3's fact at the loop's terms. Without that bound
the loop verifies with no step at all; with it, the verifier gives up unless `Carry` supplies the
identity. Asserting the next value of the invariant inline instead of the call also runs out of
resource. Placeholders: `a: seq<nat>` with every element `< c`, a weight `u`, the unit `m >= 1`.

| Experiment | Verifier |
|---|---|
| probe `Carry(h, m, w, u * (a[i] * a[i]), t % m, t / m);` | ✗ precondition `requires y * m + z == w + x` |
| off R4 `Carry(h, m, w, u * (a[i] * a[i]), t / m, t % m);` | ✗ out of resource `method R4_step_lemma` |
| probe `assert (h + t / m) * m + t % m == u * SumSq(a[..i + 1]);` | ✓ known |

The first probe swaps the quotient and the remainder: the call's `requires` is then not the known
decomposition, and the call itself fails. The last probe, after the call, shows the next value of
the invariant is known there. Here `Carry`'s own identity, asserted inline at the same terms,
also verifies; in the exercise, with `/` and `%` in the loop, the identity inline runs out of
resource (Traps), so the lemma is the form that works in both. A ghost value is an ordinary lemma
argument: a lemma call is ghost code, so in the exercise you pass `Val(q, B)` for `v`. The exercise's step identity is
about `v * B + y`, the value of `q` with the new digit `y` appended (R1), and the decomposition is
the one that your division helper (R3) ensures for its two results.

The exercise combines the four: R1 for `q` and its invariants, R2 for the prefix of `a`, R3 for the
new digit, R4 for the value invariant.

## Traps

- **"Out of resource" is the expected first error in this topic.** It does not mean the statement
  is false: it means the verifier gave up. In `ShortDiv` it appears once the loop and its
  invariants are in (the empty stub gives postcondition errors): with `/` and `%` in the loop most
  missing steps give it, on the whole method. With the division in a helper method most of them
  give an error at a line instead. The message names no line, so check each invariant and each helper's
  `requires` and `ensures` against the SKELETON one at a time. The fix is one nonlinear fact per helper lemma, a case split, or a regrouping assert.
- **Keep `/` and `%` out of the loop.** A loop that computes `t / d` and `t % d` itself, with a
  lemma for `(r * B + x) / d < B` beside R4's step lemma, can verify, but only just: another random
  seed of the solver is enough to make it run out of resource. If that lemma ensures only the
  product bound `r * B + x < d * B`, `ShortDiv` always does, even with `assert t / d < B;` after the
  call. A helper method that returns the quotient and the remainder hides both operators.
- **The value identity belongs in a lemma.** With `/` and `%` in the loop, asserting the update
  identity in the body instead of calling a step lemma makes `ShortDiv` run out of resource. As a
  lemma on bare variables it needs an empty body (R4).
- **`Val` is ghost.** `r := Val(a, B) % d;` is rejected before verification ("a call to a ghost
  function is allowed only in specification contexts"). `var v := Val(a, B);` is accepted, but `v`
  is inferred to be ghost, so `r := v % d;` is rejected too ("ghost variables such as v are
  allowed only in specification contexts"). `Val` belongs in invariants,
  asserts and lemma arguments.
- **Big-endian here.** `Val` peels off the **last** digit, the least significant one, so the loop
  runs from `a[0]`, the most significant digit, and appends to `q`. The bignum hards use the
  little-endian `Value`, which peels off `s[0]`.
- **Euclidean, not truncating.** `-7 / 3 == -3` and `-7 % 3 == 2` in Dafny; C, Java and Rust give
  `-2` and `-1`. Here every number is a `nat`, so nothing needs a sign split.
- **A positive divisor in every `requires` that uses `/` or `%`.** The spec has `1 <= d`. In a
  helper, `requires r < d` with `r: nat` gives `d >= 1`; without it, `(r * B + x) / d` is itself an
  error ("possible division by zero").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| append a digit | `q := q + [y];` (`Val(q + [y], B)` unfolds by itself) | R1 |
| keep facts about `q` across the loop | `invariant \|q\| == i`, `invariant Digits(q, B)` | R1 |
| unfold `Val(a[..i + 1], B)` one digit | `assert a[..i + 1][..i] == a[..i];` in the body | R2 |
| turn `a[..\|a\|]` into `a` after the loop | `assert a[..\|a\|] == a;` | R2 |
| `t / k < c` | a product bound `t < k * c` (or `t <= k * b`, `b < c`); the quotient bound follows by itself | R3 |
| a product bound from a factor bound | one `MulLe(x, y, z);` that compares a factor with the divisor | R3 |
| a loop without `/` and `%` | a helper method that returns both; its `ensures`: `y < B`, `z < d`, `y * d + z == r * B + x` | R3 |
| a nonlinear identity in a loop | a step lemma on bare variables, decomposition as `requires`, called at the quotient and the remainder | R4 |
| a ghost value in a lemma call | pass it as an argument: `L(Val(q, B), …);` | R4 |
| the decomposition of `t` by `d >= 1` | nothing: `t == (t / d) * d + t % d`, `0 <= t % d < d` are known | M060 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
