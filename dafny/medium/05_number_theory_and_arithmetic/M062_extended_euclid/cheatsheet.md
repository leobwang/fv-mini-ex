# M062 · Extended Euclid (Bezout coefficients): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** or **Wn** here is method or lemma **Rn** or **Wn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `if`, `assert`,
`var x :| P(x);`, and an `exists` goal proved by asserting its body with the witness written out (`assert a == a * 1;` for "a divides a"). What the verifier knows about `/`
and `%`: `x == (x / m) * m + x % m` and `0 <= x % m < m` for `m > 0`, with no step. **New here:**
a recursive method call with several out-parameters (`var g', x', y' := ExtGcd(…);`) as the
induction hypothesis, the `decreases` measure of a recursion on two
parameters, a lemma called at a term that equals the goal's term, and a forall statement that
proves an `ensures forall …` with one lemma call per value.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M062` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" inside `Divides`) | what the verifier knows at the end of that path does not imply that `ensures`; for a `Divides` goal, usually no witness `k` is in sight | the missing witness `assert`, lemma call or forall statement |
| Verification out of resource (ExtGcd) | the verifier gave up on the whole method within the resource limit. The statement may well be true. Here: the forall statement is missing, or the coefficient formula is wrong and not checked by its own `assert` | add the forall statement (R4); assert the identity right after the update |
| assertion might not hold | the asserted fact is not known there. For `assert a * x + b * y == g;` after the update: the formula is wrong | redo the regrouping |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the arguments you passed, the called lemma's `requires` is not known | other arguments (R3) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure (all parameters in order, compared lexicographically) | a `decreases` that does shrink; in the exercise it is given, `decreases b` |
| decreases clause might not decrease | a recursive call does not shrink the written `decreases` | call on a smaller argument |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary value | the lemma call inside the body (R4) |
| out-parameter 'x', which is subject to definite-assignment rules, might be uninitialized at this return point | a path ends without assigning `x` (the empty body) | assign every out-parameter on every path |

---

## Part 1 · `ExtGcd`

Statement: for natural numbers `a, b`, not both 0, return `g` and integers `x, y` with
`a * x + b * y == g` (the **Bezout identity**; `x, y` are the **Bezout coefficients**), where
`g > 0` divides `a` and `b` and every common divisor `d` of `a` and `b` divides `g`, so `g` is
gcd(a, b). `Divides(d, n)` is `exists k :: n == d * k`, not `n % d == 0`. The recursion is
Euclid's, gcd(a, b) = gcd(b, a % b) and gcd(a, 0) = a, and the coefficients come back up from the
recursive call. `DividesLinear` (if `d` divides `a` and `b`, it divides `a * x + b * y`) is GIVEN.

### The recursive call is the induction hypothesis

**R1 · a recursive call `u, v := M(e);`** changes the **context**: `M`'s `ensures` at the
argument `e` become known, about the names `u, v` you bound. That is the induction hypothesis of
a recursive method. First `M`'s `requires` at `e` become goals, and so does termination: `e` must
be smaller in `M`'s `decreases` measure. In the guide, `R1_coins(n)` writes `n >= 8` as
`3 * i + 5 * j`: after the call at `n - 3` the verifier knows `3 * i' + 5 * j' == n - 3`, and the
new coefficients are computed from `i', j'`. Placeholders: `n: nat` with `n >= 8`; out-parameters
`i, j: nat`.

| Experiment | Verifier |
|---|---|
| probe `i', j' := R1_coins(n);` | ✗ termination `i', j' := R1_coins(n);` |
| off R1 `i', j' := R1_coins(n - 3);` | ✗ postcondition `ensures 3 * i + 5 * j == n` |
| probe `assert 3 * i' + 5 * j' == n - 3;` | ✓ known |

The first probe calls at `n` itself: it is not smaller, so the call fails its termination goal.
In the exercise, the call's `ensures` say that `g` divides `b` and `a % b`, that
`b * x' + (a % b) * y' == g`, and that every common divisor of `b` and `a % b` divides `g`.

### The termination measure

**R2 · `decreases e`** changes the **goal list**: every recursive call must make `e` smaller and
keep it `>= 0`; nothing else is compared. Without it Dafny compares all parameters in order,
lexicographically. In the guide the call `R2_measure(a + b, b - 1)` makes the first parameter
larger, so the default measure `(a, b)` does not drop although `b` does. Placeholders: `a b: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases b` | ✗ termination `s := R2_measure(a + b, b - 1);` |
| probe `s := R2_measure(a, b);` | ✗ termination `s := R2_measure(a, b);` |

The exercise's `decreases b` is frozen in the spec for the same reason. Its call `ExtGcd(b, a % b)`
can make the first parameter larger (when `a < b`, the first call swaps them), so the default
`(a, b)` fails ("cannot prove termination; try supplying a decreases clause" on the call). `b`
always drops, since `0 <= a % b < b` for `b > 0`.

### A lemma call at an equal term

**R3 · a lemma call at a term that equals your goal's term** changes the **context**. A lemma's
`ensures` speaks about the terms you pass. When the verifier knows your term equals the lemma's
term (here from `x == (x / m) * m + x % m` with `x % m == 0`), it rewrites the fact by itself. So
you choose arguments that make the lemma's term your term. In the guide, `SquareMul(p, q)` gives
`Square(p * q)`; at `(x / m, m)` it gives `Square((x / m) * m)`, which is `Square(x)`.
Placeholders: `x: int`, `m > 0` with `x % m == 0`; `Square(n)` means `n == k * k` for some `k`.

| Experiment | Verifier |
|---|---|
| probe `assert Square(x);` | ✗ assertion `assert Square(x);` |
| probe `SquareMul(x, m);` | ✗ precondition `requires Square(p) && Square(q)` |
| off R3 `SquareMul(x / m, m);` | ✗ postcondition `ensures Square(x)` |

The second probe passes `x` itself, whose squareness is what we want to prove: the call's
`requires` fails. In the exercise, the GIVEN `DividesLinear` speaks about a combination
`a * x + b * y` of its two arguments; you know that `g` divides `b` and `a % b`, and that `a` is a
combination of those two.

### Proving an `ensures forall …`

**R4 · `forall n | R(n) ensures Q(n) { L(n); }`** (a forall statement) changes the **context**:
the body proves `Q(n)` for an arbitrary `n` with `R(n)` known, here by one lemma call at `n`;
afterwards `forall n :: R(n) ==> Q(n)` is known and proves an `ensures` of that shape. The fact is
then used at terms already in the proof, as the last probe shows at `n := p`. Placeholders:
`p: int` with `Square(p)`.

| Experiment | Verifier |
|---|---|
| probe `assert Square(n);` | ✓ known |
| off R4 `SquareMul(n, p);` | ✗ forall postcondition `forall n \| Square(n) ensures Square(n * p) {` |
| probe `assert Square(p * p);` | ✓ known |

In the exercise the bound variable is the divisor `d`. Once `a * x + b * y == g` holds, `g` is a
combination of `a` and `b`, so the GIVEN lemma at `d` gives `Divides(d, g)` with nothing else
about `d`; no invariant and no use of the recursive call's third `ensures` is needed (that route
also verifies, with one more forall statement). Without the forall statement the method runs out
of resource.

### Worked combination

**W1 · R1 + R4, in the skeleton's order:** `W1_power(p, n)` returns a product `r` of copies of a
square `p`, with `ensures Square(r)` and an `ensures` over every square `q`:
`Square(q) ==> Square(q * r)`. The base case `r := 1` supplies its witness (`assert 1 == 1 * 1;`);
the recursive call (R1) brings in both `ensures` about `r'`; a forall statement after the `if`
proves the `ensures forall` on both paths (R4). `Square(p * r')` in the recursive branch needs no
call of its own: it is the call's forall `ensures` used at `q := p`, a term already in the proof.
Placeholders: `p: int` with `Square(p)`, `n: nat`; out-parameter `r: int`.

| Experiment | Verifier |
|---|---|
| off W1 `assert 1 == 1 * 1;` | ✗ postcondition `ensures Square(r)` · ✗ precondition `SquareMul(q, r);` |
| off W1 `r' := W1_power(p, n - 1);` | ✗ precondition `SquareMul(q, r);` |
| probe `assert Square(p * r');` | ✓ known |
| off W1 `SquareMul(q, r);` | ✗ out of resource `method W1_power` |

Without the base-case witness, the base path fails `ensures Square(r)`, and the forall statement's
call loses its `requires Square(r)`. Without the recursive call, `r'` stays `0` and nothing says
`Square(p * 0)`. Without the call inside the forall statement, the method runs out of resource, as
the exercise does without its step 5. The exercise follows the same order: base-case witnesses,
the recursive call, then one forall statement after the `if`; its middle step (g divides a) is R3.

## Traps

- **"Out of resource" is the expected first error in this topic.** It does not mean the statement
  is false: the verifier gave up. Here it comes from a missing forall statement, or from a wrong
  coefficient formula. In general the fix is one nonlinear fact per lemma, a case split, or a
  regrouping `assert`.
- **Check the coefficient formula on its own line.** With a wrong formula and no `assert`, the
  whole method runs out of resource, which says nothing about where. With
  `assert a * x + b * y == g;` right after the update, the same mistake gives "assertion might not
  hold" on that line. With the right formula the `assert` is not needed, but it costs nothing.
- **More than one answer verifies.** In the base case `a * x + 0 * y == a` holds for `x == 1` and
  any `y`. "g divides a" can come from one `DividesLinear` call or from unpacking both witnesses
  with `:|` and repacking. The forall statement can follow the `if` or sit in the recursive branch
  only (the base case needs nothing).
- **The base case needs its witnesses.** "a divides a" and "a divides 0" are `exists` goals; the
  verifier does not invent `k`, even `1` or `0`. Without one of the two `assert`s: "a postcondition
  could not be proved on this return path" on `ensures g > 0 && Divides(g, a) && Divides(g, b)`.
- **`decreases b` is frozen** (R2): the default measure `(a, b)` fails on `ExtGcd(b, a % b)`.
- **`Divides` is not `%`.** Do not route through `a % g == 0`: even with the witness named,
  `Divides(d, n) ==> n % d == 0` runs out of resource without the uniqueness lemma of
  `division_is_unique`. Stay with witnesses and `DividesLinear`.
- **Euclidean, not truncating.** `-7 / 3 == -3` and `-7 % 3 == 2` in Dafny; C, Java and Rust give
  `-2` and `-1`. Here `a, b >= 0`, so `a % b` is the usual remainder and `a / b` the usual quotient.
- **A positive divisor wherever `/` or `%` appears.** `a % b` and `a / b` may appear only where
  `b > 0` is known: in the branch after `b == 0` was handled. Otherwise: "possible division by
  zero".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing witness, call or forall statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the induction hypothesis of a recursive method | `var u, v := M(smaller);`: `M`'s `ensures` at the argument, about `u, v` | R1 |
| termination of a recursion on two parameters | `decreases e` with `e` dropping at every call (given here: `decreases b`) | R2 |
| "a divides a", "a divides 0" | `assert a == a * 1;` and `assert 0 == a * 0;` (the witness written out) | Assumed |
| check a coefficient formula | `assert a * x + b * y == g;` on the line after the update | Traps |
| a lemma's fact about your term | call it at arguments whose term equals yours by a known equation | R3 |
| `ensures forall d :: P(d) ==> Q(d)` | `forall d \| P(d) ensures Q(d) { L(d); }` | R4 |
| a recursive method with an `ensures forall` | base witness, recursive call, then the forall statement after the `if` | W1 |
| `d` divides a combination of two numbers it divides | the GIVEN `DividesLinear(d, a, b, x, y);` | R3, R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
