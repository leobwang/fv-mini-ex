# H037 · Bignum addition and subtraction: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices, extensionality asserts on slices (M020), induction by a recursive lemma call
and `{:induction false}`, and M060's entries: what the verifier knows about `/` and `%`, the
helper `MulLe`, lemma calls at chosen arguments. **New here:** induction on a function that peels
the FIRST element, through an append; turning a slice into an append; a nonlinear step inside an
induction; Euclidean `/` and `%` of a negative number; one nonlinear fact per lemma; finding the
goal that ran out of resource (`{:isolate_assertions}`); a loop over two inputs of different
lengths; ruling out a case with a bound.

**Symbols.** Integers only (`int`/`nat`). A bignum is a digit sequence `s: seq<nat>` in a base
`B >= 2`, little-endian: `s[0]` is the least significant digit. `Digits(s, B)`: every digit is
`< B`. `Value(s, B) = s[0] + B * Value(s[1..], B)`, `Value([], B) = 0`: the number `s` stands for,
`s[0] + s[1]·B + s[2]·B² + …`. `Pow(b, e) = b^e`. A column is one digit position `i`; its carry
(or borrow) is the 0 or 1 passed to column `i + 1`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H037` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on `L` within the resource limit. The statement may well be true: in this problem it nearly always had to find a nonlinear fact (a product of two unknowns, or `t / B`, `t % B` with a symbolic `B`) by itself. The error points at the name of `L`, not at a line | first find the goal that ran out: verify a scratch copy with `--isolate-assertions` (R5), and the error points at that goal's line. Then supply the fact with one call of a small lemma on bare variables (R3, R4), or one regrouping `assert` |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures` | the missing call or extensionality `assert` (R1, R2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of a pass, then the body, do not give the invariant for `i + 1` | the call that says how a sequence in the invariant grew (R1, R2, W1) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the called lemma's `requires` is not known | call it only where it holds: inside `if i < \|a\|` (W1), or after the call that gives the fact (R3) |
| assertion might not hold | the asserted fact is not known there | the step that supplies it; or the fact is false (R6's C-style probes) |
| result of operation might violate subset type constraint for 'nat' | an expression that must be a `nat` (a `nat` variable, or a lemma parameter of type `nat`) may be negative here: `-y` for a `nat` `y` is one | write `-(y as int)`, or use a helper with `int` parameters stated with minus (Part 5) |

---

## Part 1 · `Push` (milestone)

Statement: `Value(r + [d], B) == Value(r, B) + d * Pow(B, |r|)`. Appending a digit at the top
(the most significant end) adds `d · B^|r|`. `Value` peels the first digit, so the induction goes
on `r`, and every step has to see `r + [d]` as `r[0]` followed by `r[1..] + [d]`.

### Induction through an append

**R1 · `assert (s + t)[1..] == s[1..] + t;`** changes the **context**, and with
`{:induction false}` the recursive call is the induction hypothesis. A function that peels the
first element unfolds on `s + t` by itself (the probe), to `(s + t)[0]` and `Tot((s + t)[1..])`.
But the verifier does not see that `(s + t)[1..]` is `s[1..] + t`. The assert makes it compare the
two element by element; then the recursive call on `s[1..]` says what `Tot(s[1..] + t)` is. With
an empty `s`, `s + t` is `t`, again an extensionality fact. Placeholders: `Tot(s)`, the sum of the
elements of `s`, peeling the first; `s t: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R1 `assert s + t == t;` | ✗ postcondition `ensures Tot(s + t) == Tot(s) + Tot(t)` |
| probe `assert Tot(s + t) == (s + t)[0] + Tot((s + t)[1..]);` | ✓ known |
| off R1 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Tot(s + t) == Tot(s) + Tot(t)` |
| off R1 `R1_append(s[1..], t);` | ✗ postcondition `ensures Tot(s + t) == Tot(s) + Tot(t)` |

`Push` is R1 with `[d]` for `t` and `Value` for `Tot`. Its empty case needs nothing: `Value([d])`
unfolds to `d` by itself, and `Pow(B, 0)` to `1`. The factor `B` that `Value` puts in front of
the rest is no trouble here: Push verifies with the assert and the call alone.

## Part 2 · `ValuePrefix` (milestone)

Statement: `Value(s[..i+1], B) == Value(s[..i], B) + s[i] * Pow(B, i)`: the first `i + 1` digits
are worth the first `i` plus digit `i` times `B^i`. This is how an input's prefix grows by one
column in the loops.

### A slice is not an append

**R2 · `assert s[..j] == s[..i] + s[i..j];`** changes the **context**. R1's lemma is about a
sequence written `u + v`; a slice `s[..j]` is not written that way, so the call alone does not
apply to it. The extensionality assert says that `s[..j]` is that append; after it, the call at
`(s[..i], s[i..j])` speaks about `s[..j]`. Placeholders: `Tot`, `s: seq<int>`,
`i <= j <= |s|`.

| Experiment | Verifier |
|---|---|
| off R2 `assert s[..j] == s[..i] + s[i..j];` | ✗ postcondition `ensures Tot(s[..j]) == Tot(s[..i]) + Tot(s[i..j])` |
| off R2 `R1_append(s[..i], s[i..j]);` | ✗ postcondition `ensures Tot(s[..j]) == Tot(s[..i]) + Tot(s[i..j])` |

`ValuePrefix` is one such assert, with a one-digit tail, and one call of `Push`.

## Part 3 · `ValueBound` (milestone)

Statement: for `B >= 2` and `Digits(s, B)`, `Value(s, B) < Pow(B, |s|)`: `n` digits are worth less
than `B^n`. `Sub` needs it to show its last borrow is 0.

### A nonlinear step inside an induction

**R3 · one `MulLe` call per product in an induction step** changes the **context**. The
hypothesis (the recursive call) bounds the rest of the sequence. Multiplying that bound by the
first element, or by the base, is a product of two unknowns, which the verifier gives up on: it
runs out of resource. Name the values involved (`var q, p := …;`), then call `MulLe` once per
product. Without the recursive call, the hypothesis is missing, so the `requires` of the `MulLe`
call that needs it is not known. Placeholders: `Prod(s)`, the product of the elements of `s`
(peeling the first, `Prod([]) == 1`); `Pw(m, e) = m^e`; every element `<= m`. The guide shows
`Prod(s) <= Pw(m, |s|)`.

| Experiment | Verifier |
|---|---|
| off R3 `R3_bound(s[1..], m);` | ✗ precondition `requires a <= b && c >= 0` |
| off R3 `MulLe(s[0], m, q);` | ✗ out of resource `lemma {:induction false} R3_bound(s: seq<nat>, m: nat)` |
| off R3 `MulLe(q, p, m);` | ✗ out of resource `lemma {:induction false} R3_bound(s: seq<nat>, m: nat)` |

`ValueBound` has one product, `B` times the rest's value, and a hypothesis of the form
`v <= p - 1`. So one `MulLe` call multiplies the hypothesis by `B`, and a regrouping assert
rewrites `(p - 1) * B` as `p * B - B`. Then `s[0] <= B - 1` closes it.

## Part 4 · `Add`

Statement: `r` has `max(|a|, |b|) + 1` digits, all `< B`, and
`Value(r, B) == Value(a, B) + Value(b, B)`. The schoolbook loop: column `i` adds a's digit, b's
digit (0 past the end of the shorter input) and the carry; the digit is `t % B`, the carry `t / B`.

### One nonlinear fact per lemma

**R4 · a call of a small lemma on bare variables** changes the **context**, and that is often
what keeps the verifier within its limit. The two facts of `R4_one_fact_each`, bounds on
`(t % m) * P` and `(t / m) * P`, hold together. With an empty body, or as one assert, the verifier
runs out of resource looking for both at once. `QuotScaled` states the second on bare variables
and verifies with an empty body; with it called, the verifier finds the first by itself.
Placeholders: `m >= 2`, `0 <= t < 3 * m`, `P >= 0`; `QuotScaled(t, m, P)` ensures
`(t / m) * P <= 2 * P`.

| Experiment | Verifier |
|---|---|
| probe `assert (t % m) * P <= (m - 1) * P && (t / m) * P <= 2 * P;` | ✗ out of resource `lemma R4_one_fact_each(t: int, m: int, P: int)` |
| off R4 `QuotScaled(t, m, P);` | ✗ out of resource `lemma R4_one_fact_each(t: int, m: int, P: int)` |

In `Add`'s loop, the same holds more sharply. Three facts each verify with an empty body on bare
variables: the carry bound (`t / B <= 1` from `t < 2 * B`), the identity that puts `t % B` and
`t / B` back together (times `Pow(B, i)`), and the split of the column sum times `Pow(B, i)` into
three products, `(x + y + z) * P == x * P + y * P + z * P`. As inline asserts in the loop, the
first two run out of resource (`Add`'s SKELETON checkpoints). The third depends on how it is
written: `assert t * Pow(B, i) == x * Pow(B, i) + …;` runs out of resource, and so does the same
assert after `ghost var P := Pow(B, i);`, while the sum spelled out, `(x + y + carry) * Pow(B, i)`,
happens to pass. A helper on bare variables passes however you call it, so use one.

### Finding the goal that ran out

**R5 · `{:isolate_assertions}`** changes the **goal list**'s packaging: every goal (each `assert`,
`ensures`, loop invariant, call precondition) goes to the verifier as its own task with its own
resource budget. Two effects. "Out of resource" then points at the line of the goal that ran
out, not at the lemma's name (the probe, which without the attribute would be reported at the
lemma like R4's probe). And goals that ran out only together can pass: `R5_isolate` is
`R4_one_fact_each` with an empty body, and its two `ensures` verify one at a time. The
command-line flag `--isolate-assertions` does the same for every lemma and method of a file.
Placeholders: as in R4.

| Experiment | Verifier |
|---|---|
| off R5 `{:isolate_assertions}` | ✗ out of resource `R5_isolate(t: int, m: int, P: int)` |
| probe `assert (t * P) / m >= (t / m) * P;` | ✗ out of resource `assert (t * P) / m >= (t / m) * P;` |

`Add` and `Sub` are in the frozen spec, so the attribute cannot go on them, and the checker
verifies them without it. Use the flag to locate, on a scratch copy:
`.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 --isolate-assertions <path>`.
Run on copies of the finished `Add` with one step removed, it points at: the invariant line with
`carry <= 1` (no carry helper); the value invariant (no split helper, no three-part split, a
missing `ValuePrefix` call; a missing `Push` becomes "could not be proved to be maintained" there);
`ensures Value(r, B) == …` (no final `Push`, no extensionality assert after the loop). `Sub` is
the same with `borrow <= 1`, and `ensures Value(r, B) + Value(b, B) == …` without `ValueBound`.
An inline assert that runs out points at its own line. Then supply the fact and run without the
flag: isolated goals have more budget, so some pass there and not in the real run (the carry
bound as an inline assert in `Add` is one).

### Worked combination

**W1 · R1 + R2 in a loop over two inputs of different lengths:** `s[i]` is `a[i] + b[i]`, with an
element past the end of the shorter input read as 0, and `Tot(s) == Tot(a) + Tot(b)`. The
invariant cuts each input's prefix at the smaller of `i` and its length, so once `i` passes the
end the prefix is the whole input and stays put. In the body, R2 grows a prefix by one element,
only inside that input (unguarded, its `requires` fails, the probe). R1 grows `s` by one element.
After the loop the invariant is about `a[..|a|]` and `b[..|b|]` (the second probe), and one
extensionality assert makes those `a` and `b`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant Tot(s) == Tot(a[..Min(i, \|a\|)]) + Tot(b[..Min(i, \|b\|)])` | ✗ postcondition `ensures Tot(s) == Tot(a) + Tot(b)` |
| probe `R2_slice(a, i, i + 1);` | ✗ precondition `requires i <= j <= \|s\|` |
| off W1 `if i < \|a\| { R2_slice(a, i, i + 1); }` | ✗ invariant maintained `invariant Tot(s) == Tot(a[..Min(i, \|a\|)]) + Tot(b[..Min(i, \|b\|)])` |
| off W1 `if i < \|b\| { R2_slice(b, i, i + 1); }` | ✗ invariant maintained `invariant Tot(s) == Tot(a[..Min(i, \|a\|)]) + Tot(b[..Min(i, \|b\|)])` |
| off W1 `R1_append(s, [x + y]);` | ✗ invariant maintained `invariant Tot(s) == Tot(a[..Min(i, \|a\|)]) + Tot(b[..Min(i, \|b\|)])` |
| probe `assert Tot(s) == Tot(a[..\|a\|]) + Tot(b[..\|b\|]);` | ✓ known |
| off W1 `assert a[..\|a\|] == a && b[..\|b\|] == b;` | ✗ postcondition `ensures Tot(s) == Tot(a) + Tot(b)` |

`Add` is W1 with two changes: each column's value is weighted by `Pow(B, i)` (Push and
ValuePrefix instead of R1 and R2), and the carry term `carry * Pow(B, i)` joins `Value(r, B)` on
the left of the invariant. Those weights are where the R4 helpers come in.

## Part 5 · `Sub`

Statement: for `|b| <= |a|` and `Value(b, B) <= Value(a, B)`, `r` has `|a|` digits, all `< B`, and
`Value(r, B) + Value(b, B) == Value(a, B)`. Column `i` is `a[i] - b[i] - borrow` (b's digit 0 past
its end), an `int` that may be negative.

### Euclidean `/` and `%` of a negative number

**R6 · `t / m` and `t % m` for a negative `t`** change the **context** exactly as for a positive
one, because Dafny's division is Euclidean: for `m > 0`, `0 <= t % m < m` and
`t == (t / m) * m + t % m`, so the quotient rounds DOWN. For `-m <= t < 0` that gives
`t % m == t + m` and `t / m == -1`, with no step. C, Java and Rust truncate toward zero and would
give `t % m == t`, `t / m == 0`; in Dafny those are false, and their probes fail.
Placeholders: `m >= 2`, `-m <= t < 0`; the literals `-7 / 3 == -3`, `-7 % 3 == 2`.

| Experiment | Verifier |
|---|---|
| probe `assert (-7) / 3 == -3;` | ✓ known |
| probe `assert (-7) % 3 == 2;` | ✓ known |
| probe `assert t % m == t + m;` | ✓ known |
| probe `assert t / m == -1;` | ✓ known |
| probe `assert t % m == t;` | ✗ unknown |
| probe `assert t / m == 0;` | ✗ unknown |

So in `Sub` the digit of a column `t` is `t % B` whatever the sign of `t`, and the borrow is
`-(t / B)`: 1 for a negative column, 0 otherwise. The same split lemma as `Add`'s puts them back
together, since `t == (t / B) * B + t % B` holds for negative `t` too. The carry helper must now
also give `-1 <= t / B <= 0` for `t < B`, so that `-(t / B)` fits a `nat` borrow `<= 1`.
(Testing `t < 0` and adding `B` works as well, with a split helper written for that form.)

The three-part split is the one place where `Sub` wants its own helper: state it with minus,
`(x - y - z) * P == x * P - y * P - z * P`, and call it on `a[i]`, `y`, `borrow`. Reusing `Add`'s
sum helper on negated arguments goes wrong twice. `-y` for a `nat` `y` is rejected ("result of
operation might violate subset type constraint for 'nat'"); with `-(y as int)` it is accepted, but
next to `Split` the loop runs out of resource. Stating the split in the borrow form,
`(t % B) * P - (-(t / B)) * (B * P) == t * P`, rescued that combination in one arrangement of the
loop and not in another, so do not rely on it. With the minus helper, either split form works.

### Worked combination

**W2 · R3 + a case the bound rules out:** `c` is 0 or 1 and `Prod(s) - c * (Pw(m, |s|) + 1)` is
not negative. `c == 1` would need `Prod(s) > Pw(m, |s|)`, which R3's bound forbids; after the
call, the verifier does the case split on `c` by itself.

| Experiment | Verifier |
|---|---|
| off W2 `R3_bound(s, m);` | ✗ postcondition `ensures c == 0` |

`Sub` ends the same way. After the loop the invariant is about `a[..|a|]` and `b[..|b|]`, and
W1's extensionality assert makes those `a` and `b`; without it, `Sub` runs out of resource. Then
`Value(r, B) - borrow * Pow(B, |a|)` is `Value(a, B) - Value(b, B) >= 0`, and `ValueBound(r, B)`
rules out `borrow == 1`.

## Traps

- **"Out of resource" is the expected first error in this problem.** It does not mean the
  statement is false: the verifier gave up. Both methods, without one of their helper calls, give
  "Verification out of resource (Add)" or "(Sub)", and the message names no line. Find the goal
  first: verify a scratch copy with `--isolate-assertions` (R5), and the error points at the
  invariant, `ensures` or `assert` that ran out. Then look for the nonlinear fact it would have to
  find by itself and supply it: one nonlinear fact per lemma (R4), a case split, or a regrouping
  assert. Confirm without the flag: isolated goals have more budget.
- **A fact about `t / B` or `t % B` inline is not the same as in its own lemma.** `assert t / B
  <= 1;` in `Add`'s loop runs out of resource; the same fact as a lemma on bare variables, with an
  empty body, verifies, and calling it fixes the loop. Even an assert that only multiplies out a
  sum (the three-part split) is fragile inline: written with `t`, or with a ghost variable for
  `Pow(B, i)`, it runs out of resource. Make it a helper too.
- **Euclidean, not truncating.** `-7 / 3 == -3` and `-7 % 3 == 2` in Dafny; C gives `-2` and `-1`.
  That is why `t % B` is a valid digit and `-(t / B)` a valid borrow for a negative column (R6).
- **A positive divisor in every `requires`.** Every `/` and `%` here is by `B` with `B >= 2` (or
  `m >= 2` in the guide). Your carry and split helpers need `B >= 2` in their `requires` too: their
  facts depend on it.
- **`{:induction false}` on the milestones.** Dafny's automatic induction is off there, so the
  hypothesis is the recursive call you write. Without the attribute, Dafny would supply `Push`'s
  hypothesis by itself: `Push` then verifies with the extensionality assert alone.
- **`Value` is ghost.** Invariants and asserts may use it; code may not depend on it. `var v :=
  Value(a, B) + Value(b, B);` is accepted (v becomes ghost), but `r := r + [v];` is rejected before
  verification: "ghost variables such as v are allowed only in specification contexts". There is
  no shortcut through integers: build `r` digit by digit.
- **Call `ValuePrefix` only inside an input.** Past the end of the shorter input there is no digit
  `i`: `ValuePrefix(b, B, i)` unguarded gives "a precondition for this call could not be proved",
  on `requires i < |s|`. Guard it with `if i < |b|` (W1).
- **Sub's column is an `int`.** `var t := a[i] - y - borrow;` gets type `int`, because a
  subtraction of `nat`s may be negative; that is what lets `t % B` and `t / B` see a negative
  column. Storing it in a `nat` would fail.
- **Negating a `nat` is not a `nat`.** `Sum3(a[i], -y, -borrow, P)` with `nat` locals gives
  "result of operation might violate subset type constraint for 'nat'", although `Sum3`'s
  parameters are `int`: write `-(y as int)`. Better, state `Sub`'s three-part split with minus
  and pass `y` and `borrow` as they are.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a first-peeling function on an append | `assert (s + t)[1..] == s[1..] + t;` then the call on `s[1..]` | R1 |
| the induction hypothesis under `{:induction false}` | the recursive call `L(s[1..], …);` | R1 |
| turn a slice into an append | `assert s[..i+1] == s[..i] + [s[i]];` | R2 |
| a nonlinear step in an induction | `var v, p := …;` then `MulLe(…);` per product, plus a regrouping `assert` | R3 |
| a fact about `t / B` or `t % B` with a symbolic `B` | a lemma on bare variables, empty body, called in the loop | R4 |
| the column sum times `Pow(B, i)` as three products | a helper `(x + y + z) * P == x * P + y * P + z * P` (for `Sub`: with minus), empty body | R4 |
| which goal ran out of resource | verify a scratch copy with `--isolate-assertions` (or `{:isolate_assertions}` on a lemma of your own) | R5 |
| `t % m`, `t / m` for `-m <= t < 0` | nothing: `t % m == t + m`, `t / m == -1` are known | R6 |
| the digit and borrow of a negative column | `t % B` and `-(t / B)` | R6 |
| a loop over two inputs of different lengths | `for i := 0 to n`, prefixes cut at `Min(i, \|a\|)`, prefix lemma under `if i < \|a\|` | W1 |
| the invariant at the end is about `a[..\|a\|]` | `assert a[..\|a\|] == a;` | W1 |
| rule out a case with a bound | call the bound lemma; the verifier does the case split | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
