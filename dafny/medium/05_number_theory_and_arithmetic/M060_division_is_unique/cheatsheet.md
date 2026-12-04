# M060 · Euclidean division is unique (mod toolkit): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, `assert`, `var`, lemma calls, and
an `exists` goal proved by giving its witness. **New here:** what the verifier knows about `/` and
`%` (and what it does not), a nonlinear fact proved once in its own lemma and called at chosen
arguments, a case split that puts each call where its `requires` holds, and a decomposition
`assert` that regroups a product as `t + k * m`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M060` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on lemma `L` within the resource limit. The statement may well be true: typically it would have to find a nonlinear fact (a product of two variables) or a regrouping by itself. The error points at the lemma's name, not at a line | prove the nonlinear fact in its own lemma and call it (R2); split cases (R3); write the regrouping as an `assert` (R4) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures` | the missing call or `assert` |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the called lemma's `requires` is not known | other arguments, or move the call into the branch where it holds (R3) |
| assertion might not hold | the asserted fact is not known there. For a decomposition `assert`, usually the algebra is wrong | recheck the expansion; fix `k` |

---

## Part 1 · `DivModUnique`

Statement: for `m > 0`, if `x == q * m + r` with `0 <= r < m`, then `q` is `x / m` and `r` is
`x % m`. Dafny's `/` and `%` are Euclidean: `x % m` is in `0 .. m - 1` even for negative `x`
(`-7 / 3 == -3`, `-7 % 3 == 2`), unlike C's truncating division. The verifier knows that `x / m`
and `x % m` decompose `x`; the lemma says no other pair does.

### What the verifier knows about `/` and `%`

**R1 · `x / m` and `x % m` with `m > 0`** change the **context**: the verifier knows
`x == (x / m) * m + x % m` and `0 <= x % m < m`, with no step. It does not know the converse,
uniqueness: from `x == q * m + r` and `0 <= r < m` it cannot conclude `x / m == q` or
`x % m == r`. Nor that adding a multiple of a symbolic `m` keeps the remainder, even once.
Placeholders: `x q r: int`, `m > 0`, with `x == q * m + r` and `0 <= r < m` given.

| Experiment | Verifier |
|---|---|
| probe `assert x == (x / m) * m + x % m;` | ✓ known |
| probe `assert 0 <= x % m < m;` | ✓ known |
| probe `assert x / m == q;` | ✗ out of resource `lemma R1_div_mod` |
| probe `assert x % m == r;` | ✗ assertion `assert x % m == r;` |
| probe `assert (x + m) % m == x % m;` | ✗ out of resource `lemma R1_div_mod` |

### A nonlinear fact in its own lemma

**R2 · a lemma call `L(e1, e2, e3);`** changes the **context**: `L`'s `ensures` at the arguments
you chose becomes known, after `L`'s `requires` at those arguments is proved (a goal). Facts about
a product of two variables are where the verifier gives up most often inside a bigger proof. The
same fact, stated on bare variables in a lemma of its own, is proved with an empty body:
`lemma MulLe(a: int, b: int, c: int) requires a <= b && c >= 0 ensures a * c <= b * c { }`
("multiplying by `c >= 0` keeps the order"). The guide uses it to show `x / m <= x` for `x >= 0`:
`MulLe(1, m, x / m)` gives `1 * (x / m) <= m * (x / m)`, and R1 finishes. Asserting that same fact
inline runs out of resource. Placeholders: `x >= 0`, `m > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert 1 * (x / m) <= m * (x / m);` | ✗ out of resource `lemma R2_helper_call` |
| probe `MulLe(m, 1, x / m);` | ✗ precondition `requires a <= b && c >= 0` |
| off R2 `MulLe(1, m, x / m);` | ✗ postcondition `ensures x / m <= x` |

The second probe passes arguments where the `requires` (`m <= 1`) is not known: the call itself
fails.

### A case split

**R3 · `if c { … }`** changes the **goal list**: the goal is proved once with `c` known (inside
the branch) and once with `!c` known (the path that skips it). A helper whose `requires` holds only
when `c` does must be called inside the branch. A branch whose facts contradict each other proves
anything, so once the call has put the contradiction in context, the goal there is done. The guide
proves `x <= y ==> x / m <= y / m`: if `x / m > y / m`, then `MulLe(y / m + 1, x / m, m)` gives
`(y / m + 1) * m <= (x / m) * m`, so `(x / m) * m` is at least one whole `m` above `(y / m) * m`.
With R1 that contradicts `x <= y`: `(x / m) * m <= x <= y < (y / m) * m + m`. Placeholders:
`x <= y`, `m > 0`.

| Experiment | Verifier |
|---|---|
| probe `MulLe(y / m + 1, x / m, m);` | ✗ precondition `requires a <= b && c >= 0` |
| off R3 `MulLe(y / m + 1, x / m, m);` | ✗ out of resource `lemma R3_case_split` |
| probe `assert false;` | ✓ known |

The first probe is the same call before the `if`: there `y / m + 1 <= x / m` is not known. The
last probe sits inside the branch, after the call: the branch is impossible, so even `false`
verifies.

### Worked combination

**W1 · R2 + R3:** the quotient is never farther from 0 than `x`: `x / m <= x` for `x >= 0` and
`x <= x / m` for `x < 0`. One branch per sign, each with its own `MulLe` call, because each call's
`requires` holds only in its branch (`x / m >= 0`, respectively `-(x / m) - 1 >= 0`).

| Experiment | Verifier |
|---|---|
| off W1 `MulLe(1, m, x / m);` | ✗ out of resource `lemma W1_quotient_toward_zero` |
| off W1 `MulLe(1, m, -(x / m) - 1);` | ✗ postcondition `ensures if x >= 0 then x / m <= x else x <= x / m` |

`DivModUnique` has W1's shape: two branches (`q > x / m`, `q < x / m`), each closed by one helper
call that shows the two quotients are a whole `m` apart.

## Part 2 · `ModAddMul`

Statement: for `m > 0`, `(a + k * m) % m == a % m`. R1's last probe shows the verifier cannot do
this even for `k = 1`. No new entry: this is one R2 call of `DivModUnique`, at arguments you
choose. `a + k * m` visibly has a quotient and a remainder once you write `a` as
`(a / m) * m + a % m`. Pass those as `q` and `r`. The call's `requires` are then goals that R1
and multiplying out `(a / m + k) * m` prove, and its `ensures` gives `(a + k * m) % m`.

## Part 3 · `ModMul`

Statement: for `m > 0`, `(a * b) % m == ((a % m) * (b % m)) % m`. The remainder of a product
depends only on the remainders of the factors.

### A decomposition assert

**R4 · `assert e == t + k * m;`** changes the **context**. The verifier does not multiply out a
product of sums when it would also have to invent how to regroup the result. You write the
regrouped form. The verifier checks that one line's algebra (with R1's decomposition of `x`), and
afterwards knows the equation. Here it also gives the witness `k == (x / m) * y` of the `exists`.
Placeholders: `x y: int`, `m > 0`.

| Experiment | Verifier |
|---|---|
| off R4 `assert x * y == (x % m) * y + ((x / m) * y) * m;` | ✗ postcondition `ensures exists k :: x * y == (x % m) * y + k * m` |

### Worked combination

**W2 · R4 + R2:** for `x, y >= 0`, `((x % m) * y) / m <= (x * y) / m`. Name the pieces
`q, r := x / m, x % m`. R3's lemma is called at `r * y` and `r * y + (q * y) * m`, so its
`ensures` is about those two terms, while the goal is about `x * y`. The decomposition `assert`
says they are equal.

| Experiment | Verifier |
|---|---|
| off W2 `assert x * y == r * y + (q * y) * m;` | ✗ out of resource `lemma W2_decompose_then_call` |
| off W2 `R3_case_split(r * y, r * y + (q * y) * m, m);` | ✗ out of resource `lemma W2_decompose_then_call` |

`ModMul` decomposes both factors: `(qa * m + ra) * (qb * m + rb)` is `ra * rb` plus a multiple of
`m`. Name that multiplier `k`, assert the decomposition, and call `ModAddMul` at `(ra * rb, k, m)`.

## Traps

- **"Out of resource" is the expected first error in this topic.** It does not mean the statement
  is false: it means the verifier gave up. All three empty lemmas give it. Look for the nonlinear
  fact or the regrouping it would have to find, and supply it (R2, R4).
- **A nonlinear fact in its own lemma is the robust route, not the only one.** Inline, the same
  fact sometimes verifies and sometimes runs out of resource, depending on how it is written. In
  `DivModUnique` the order forms `assert (x / m + 1) * m <= q * m;` and
  `assert (q + 1) * m <= (x / m) * m;` happen to verify inline in place of the two calls, but the
  subtraction form `assert (q - x / m) * m >= m;` runs out of resource. A helper call on bare
  variables works however the terms are written.
- **Euclidean, not truncating.** `-7 % 3 == 2` and `-7 / 3 == -3` in Dafny. C, Java and Rust give
  `-1` and `-2`. Nothing in this problem needs a sign split on `x`.
- **Every `%` and `/` here has `m > 0` in a `requires`.** Without it, `x % m` is itself an error
  ("possible division by zero"), and R1's facts need `m > 0`. Every call of these lemmas must
  prove it at its arguments.
- **In `ModMul`, the decomposition `assert` checks your `k`.** A wrong `k` gives "assertion might not
  hold" on it, which is more useful than "out of resource" on the lemma. With the quotients named
  (`qa`, `qb`), dropping the `assert` makes `ModMul` run out of resource.
- **No standard library.** `import opened Std.Arithmetic.DivMod` fails ("module Std does not exist")
  under the checker's flags, so these lemmas are proved by hand. Later problems in this topic ship
  them as GIVEN, below a `// GIVEN (proved in division_is_unique)` banner.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the decomposition of `x` by `m > 0` | nothing: `x == (x / m) * m + x % m`, `0 <= x % m < m` are known | R1 |
| `x / m == q`, `x % m == r` from `x == q * m + r`, `0 <= r < m` | `DivModUnique(x, m, q, r);` (the exercise) | R1 |
| a fact about a product of two variables | `lemma MulLe(a: int, b: int, c: int) requires a <= b && c >= 0 ensures a * c <= b * c { }` | R2 |
| use a lemma at particular terms | `L(e1, e2, e3);`: its `requires` at those terms become goals, its `ensures` become known | R2 |
| a helper whose `requires` holds only in one case | `if c { L(…); } else if d { L(…); }` | R3, W1 |
| close an impossible branch | the call that puts the contradiction in context; nothing else | R3 |
| regroup a product as `t + k * m` | `var k := …; assert e == t + k * m;` | R4, W2 |
| an `exists k :: …` goal | `assert` the body with the witness term in place of `k` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
