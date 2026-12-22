# H150 · Exact segment intersection, collinear cases included: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `proof fn`, `spec fn`, `requires`/`ensures`, `proof { }` blocks,
tuples, enums. From E148: widening `i32` to `i64`, the sign of a cross product, and
`assert … by (nonlinear_arith) requires …`. **New here:** proving an `exists` with a witness and
opening one with `choose`; staging identities between products; fixing the sign of a denominator;
reading signs off an equation; using symmetry so that a case is proved once; an exact test, proved in
both directions.

**The words used here.** The *cross product* `cross(o, a, b)` is positive when `b` is to the left of
the line from `o` to `a`, negative to the right, 0 on it. Two points are on *opposite sides* of a line
when their cross products with it have opposite signs. The *extent* of a segment along `x` is the
difference of its ends' `x`. A *witness* is a value that makes the body of an `exists` true.
*Soundness*: when the code says true, there is a common point. *Completeness*: when there is a common
point, the code says true.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H150` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `r <==> common_point(…)`, only `common_point(…)` marked ✘ | the code may return true where no witness is known | a lemma that ends in a witness (R1), or its mirror image (R7) |
| the same, with `common_point(…)` and `r` both ✘ | the code may return false although there is a common point, or neither half is proved | first check that the code has all five cases, then the completeness half (R8) |
| assertion failed on `is_common(…)` or another named predicate, with ✘ on one line of its body | that line is not known at these arguments | `… > 0` ✘: the sign (R3). An equation ✘: an identity is missing or not regrouped (R2) |
| assertion failed, on a `by (nonlinear_arith)` assert | its own `requires` do not imply it, or the prover did not find the proof | add the missing fact, often a sign (R4) |
| assert_nonlinear_by: Resource limit (rlimit) exceeded, or a check that does not come back | the step is too large for the prover | stop it if it still runs, then stage it: name the sums, one product per step (R2) |
| requires not satisfied | a fact in the `requires` of a `nonlinear_arith` assert is not known there | prove it in its own `assert` first (W2) |
| precondition not satisfied, `failed precondition` in a lemma's `requires` | the call does not know that clause at these arguments | look at which argument is exchanged (R7), or prove the clause first |
| note: function body check: not all errors may have been reported | Verus listed only the first failures of that function | fix the listed ones and rerun |

In the trees `old(x)` is the parameter `x` as passed in, `0 - d` is `-d`, `tmp%%` is a value without a
name, and hex literals print in decimal.

---

## Part 1 · `segments_intersect`

Statement: `p1`, `p2`, `p3`, `p4` are points with `i32` coordinates within `±(2^30 - 1)`. Return true
exactly when `common_point(p1, p2, p3, p4)`: there are integers `den > 0` and `0 <= t, s <= den` with
`den * p1 + t * (p2 - p1) == den * p3 + s * (p4 - p3)` in both coordinates. The five tests come from
CLRS. The spec does not mention them, so both directions have to be proved.

### A witness

**R1 · `assert(P(w));` for a goal `exists|x| #[trigger] P(x)`** changes the **goal**. The verifier
does not search for a witness. It uses one only when the term `P(w)` is in the context, so write it
down. The assert itself then has the body of `P` at `w` as its goal, and the ✔/✘ tree shows which
part fails. This works because the body has a name: `P` is the trigger. Placeholders:
`pays(a, b, total, i, j)` says that `i` coins of value `a` and `j` coins of value `b` make `total`;
`can_pay(a, b, total)` is `exists|i, j|` of it.

| Experiment | Verifier |
|---|---|
| probe `assert(2 * a + 1 * b == 2 * a + b);` | ✓ known |
| probe `assert(can_pay(a, b, 2 * a + b));` | ✗ unknown |
| probe `assert(pays(a, b, 2 * a + b, 1, 1));` | ✗ assertion `assert(pays(a, b, 2 * a + b, 1, 1));` · ✘ `1 * a + 1 * b == 2 * a + b` |
| off R1 `assert(pays(a, b, 2 * a + b, 2, 1));` | ✗ postcondition `can_pay(a, b, 2 * a + b),` |

The first two probes together: the arithmetic is known, the `exists` is not.

### Identities between products

**R2 · staged `by (nonlinear_arith)` steps** change the **context**. The default solver treats a
product of variables as one unknown number: it does not multiply out (`a * (x + y)`) and it does not
regroup (`a * (t * c)`). Both are `nonlinear_arith` steps. Keep each step small: give a sum a name,
put only the equations that the step uses into `requires`, and let the default solver chain the
results, because that part is linear. Placeholders: `q` items packed as `t` boxes of `c` and `r`
boxes of `d`, each item costs `a`.

| Experiment | Verifier |
|---|---|
| probe `assert(a * q == a * (t * c) + a * (r * d));` | ✗ unknown |
| off R2 `assert(a * q == a * (t * c) + a * (r * d)) by (nonlinear_arith) requires q == t * c + r * d;` | ✗ postcondition `a * q == t * (a * c) + r * (a * d),` |
| probe `assert(a * (t * c) == t * (a * c));` | ✗ unknown |
| off R2 `assert(a * (t * c) == t * (a * c)) by (nonlinear_arith);` | ✗ postcondition `a * q == t * (a * c) + r * (a * d),` |
| off R2 `assert(a * (r * d) == r * (a * d)) by (nonlinear_arith);` | ✗ postcondition `a * q == t * (a * c) + r * (a * d),` |

In the exercise size matters. The whole equation of `lemma_cramer` or `lemma_weighted_sides` as one
assert, over the coordinates or with several equations in `requires`, ends in "Resource limit (rlimit)
exceeded". That can take well under a minute or many minutes, so do not wait for it. What is cheap
is a pure identity: no `requires`, only names for the differences of the coordinates, true just by
multiplying out. Even with products of three factors it is one quick step. So name the differences,
prove the pure identity, and connect it to the coordinates in small steps of their own.

**R3 · negating an equation** changes the **goal**. For the default solver, the product of `-k` and
`x` has nothing to do with the product of `k` and `x`. So a witness whose denominator came out
negative cannot simply be negated: state the negated equation as its own step. The exec-looking
`-k * x` means `(-k) * x`. Placeholders: `k x t u y: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(-k * x == -(k * x));` | ✗ unknown |
| probe `assert(-(k * x + t * u) == -(k * y));` | ✓ known |
| off R3 `assert(-k * x + -t * u == -k * y) by (nonlinear_arith) requires k * x + t * u == k * y;` | ✗ postcondition `-k * x + -t * u == -k * y,` |

### From products back to their factors

**R4 · cancelling a positive factor** changes the **context**. From `k * a <= k * b` and `k > 0` follows
`a <= b`, but only `nonlinear_arith` knows it. The default solver compares the two products and says
nothing about `a` and `b`. The sign of `k` belongs in `requires`: for a negative `k` the claim is
false. Placeholders: `k > 0`, and `m` between `k * a` and `k * b`.

| Experiment | Verifier |
|---|---|
| probe `assert(k * a <= k * b);` | ✓ known |
| probe `assert(a <= b) by (nonlinear_arith) requires k * a <= k * b;` | ✗ unknown |
| off R4 `assert(a <= b) by (nonlinear_arith) requires k > 0, k * a <= k * b;` | ✗ postcondition `a <= b,` |

The other direction builds a bound (`r4_part_way`): a value that is `n` parts of `k` on the way from
`a` to `b` lies between them. The first step multiplies two inequalities, `n <= k` and `0 <= b - a`;
the second multiplies out (R2). Placeholders: `k` litres of paint cost `m`; `n` of them cost `b` per
litre, the others `a`. The default solver finds the lower bound alone, but not the upper one. Here
`a <= b` is known. If it is not, the claim has two cases, joined by `||`.

| Experiment | Verifier |
|---|---|
| probe `assert(k * a <= m);` | ✓ known |
| off R4 `assert(0 <= n * (b - a) <= k * (b - a)) by (nonlinear_arith) requires 0 <= n <= k, a <= b;` | ✗ postcondition `k * a <= m <= k * b,` |
| probe `assert(m <= k * b);` | ✗ unknown |
| off R4 `assert(k * (b - a) == k * b - k * a) by (nonlinear_arith);` | ✗ postcondition `k * a <= m <= k * b,` |

**R5 · signs from an equation** change the **context** in the same way. When the weights are positive,
an equation between products says how the signs of the other factors go together. Placeholders: two
conveyor belts move `u` and `v` mm per tick (negative: backwards); after `m > 0` and `n > 0` ticks
they have moved the same distance, `m * u == n * v`.

| Experiment | Verifier |
|---|---|
| probe `assert(v > 0);` | ✗ unknown |
| off R5 `assert(v > 0) by (nonlinear_arith) requires m > 0, n > 0, m * u == n * v, u > 0;` | ✗ postcondition `v > 0,` |

### Opening an `exists`, and symmetry

**R6 · `let (i, j) = choose|i: int, j: int| #[trigger] P(i, j);`** changes the **context**. When the
`exists` is known, `P(i, j)` holds for the chosen pair, and so does its body. Nothing else is known
about the pair. To prove another `exists`, build a new witness from it (R1). Placeholders: the coins of
R1; the lemma says that the order of the two coin values does not matter. `choose` gives a pair you
did not pick. If you already hold a pair and need the same facts about it afterwards, write the
lemma for that pair: `requires pays(a, b, total, i, j)`, `ensures pays(b, a, total, j, i)`.

| Experiment | Verifier |
|---|---|
| probe `assert(i * a + j * b == total);` | ✓ known |
| probe `assert(can_pay(b, a, total));` | ✗ unknown |
| off R6 `assert(pays(b, a, total, j, i));` | ✗ postcondition `can_pay(b, a, total),` |

**R7 · a lemma call with exchanged arguments** changes the **context**. A case that mirrors one already
proved needs no second proof. Call the first case's lemma on the exchanged arguments; that gives a
statement about the exchanged problem. The symmetry lemma (R6) turns it back. Placeholders:
`r7_first` pays `n * a` with coins of value `a`; `r7_second` pays `n * b` with coins of value `b`.

| Experiment | Verifier |
|---|---|
| probe `r7_first(a, b, n);` | ✓ known |
| off R7 `r7_first(b, a, n);` | ✗ precondition `r6_swap(b, a, n * b);` |
| probe `assert(can_pay(a, b, n * b));` | ✗ unknown |
| off R7 `r6_swap(b, a, n * b);` | ✗ postcondition `can_pay(a, b, n * b),` |

The first probe verifies, but the call is useless: it is about `n * a`. The same idea works for the two
axes: a lemma that needs different `x` values also covers a vertical segment, when a `spec fn` that
exchanges `x` and `y` is applied to every point.

### The negative half

**R8 · `if P { … }` in a proof** changes the **goal** of a negative claim. To show `!P`, open a branch
in which `P` is known, take it apart (R6), and derive something impossible. The branch then has no
case left, and after the `if` only `!P` remains. Placeholders: the belts of R5;
`can_meet(u, v)` is `exists|m, n|` of `meets(u, v, m, n)`.

| Experiment | Verifier |
|---|---|
| probe `assert(!can_meet(u, v));` | ✗ unknown |
| off R8 `r5_signs(m, n, u, v);` | ✗ postcondition `!can_meet(u, v),` |
| probe `assert(false);` | ✓ known |

`assert(false)` is known inside the branch, after the lemma call: `v > 0` and `v <= 0` cannot both
hold. The function verifies because that branch is impossible.

### The code

**R9 · `match (f(x), g(y)) { (A, B) \| (B, A) => …, _ => … }`** changes the **context** of each arm: the
arm knows which variants the two calls returned, so also what their `ensures` say about them. The
`\|` joins two patterns with the same result. An exec `==` on an enum without `PartialEq` does not
compile (E0369), so `match` is the way to test it. Placeholders: `way(v)` returns `Fwd`, `Back` or
`Still`.

| Experiment | Verifier |
|---|---|
| off R9 `\| (Way::Back, Way::Fwd)` | ✗ postcondition `r <==> (u > 0 && v < 0) \|\| (u < 0 && v > 0),` · ✘ `r` |

### Worked combinations

**W1 · R1 + R3 + R5 + R6 + R8 + R9:** an exact test for an `exists`. The code looks only at the two
signs: the belts can meet exactly when they move the same way or both stand still. When the code
says true there is a witness for each way of being true: `m = v`, `n = u` forwards, `m = -v`,
`n = -u` backwards (the weights must be positive, and R3 fixes the product), `m = n = 1` when both
stand still. When it says false, `if can_meet(…)` opens the `exists` and `w1_same_way` contradicts it.

| Experiment | Verifier |
|---|---|
| off W1 `assert((u > 0 <==> v > 0) && (u < 0 <==> v < 0)) by (nonlinear_arith) requires m > 0, n > 0, m * u == n * v;` | ✗ postcondition `u > 0 <==> v > 0,` · ✗ postcondition `u < 0 <==> v < 0,` |
| off W1 `w1_same_way(u as int, v as int);` | ✗ postcondition `r <==> can_meet(u as int, v as int),` · ✘ `can_meet(old(u), old(v))` · ✘ `r` |
| off W1 `assert(meets(u as int, v as int, v as int, u as int));` | ✗ postcondition `r <==> can_meet(u as int, v as int),` · ✘ `can_meet(old(u), old(v))` |
| probe `assert(meets(u as int, v as int, v as int, u as int));` | ✗ assertion `assert(meets(u as int, v as int, v as int, u as int));` · ✘ `v > 0` |
| off W1 `assert(-v * u == -u * v) by (nonlinear_arith);` | ✗ assertion `assert(meets(u as int, v as int, -v, -u));` · ✘ `(0 - v) * u == (0 - u) * v` |
| off W1 `assert(meets(u as int, v as int, -v, -u));` | ✗ postcondition `r <==> can_meet(u as int, v as int),` · ✘ `can_meet(old(u), old(v))` |
| off W1 `assert(meets(u as int, v as int, 1, 1));` | ✗ postcondition `r <==> can_meet(u as int, v as int),` · ✘ `can_meet(old(u), old(v))` |

The probe sits in the branch where both belts move backwards.

**W2 · R2 + R4:** eliminate an unknown. Multiply the first equation by `b2`, the second by `b1`, and
subtract: `y` is gone. The factor of `x` that is left is `k = a1 * b2 - a2 * b1`. If the right sides
cancel too and `k > 0`, then `x` is 0. The plain `assert(k * x == 0);` between the two steps keeps
the errors apart. Placeholders: two linear equations in `x` and `y` with coefficients `a1 b1 a2 b2`
and right sides `c1 c2`.

| Experiment | Verifier |
|---|---|
| probe `assert(k * x == c1 * b2 - c2 * b1);` | ✗ unknown |
| off W2 `assert(k * x == c1 * b2 - c2 * b1) by (nonlinear_arith) requires k == a1 * b2 - a2 * b1, a1 * x + b1 * y == c1, a2 * x + b2 * y == c2;` | ✗ assertion `assert(k * x == 0);` |
| probe `assert(x == 0);` | ✗ unknown |
| off W2 `assert(x == 0) by (nonlinear_arith) requires k > 0, k * x == 0;` | ✗ postcondition `x == 0,` |

In the exercise the two equations are the two coordinates of `is_common`, and the unknown to
eliminate is `s`. W1 has two signs and three ways of being true; the exercise has four signs, five
ways, and one situation in which the signs decide nothing.

## Traps

- **Four signs are not enough.** When all four points are on one line, every cross product is 0,
  whether the segments overlap or not: `(0,0)-(4,0)` meets `(2,0)-(6,0)`, and `(0,0)-(2,0)` does not
  meet `(4,0)-(6,0)`. The range tests decide.
- **An endpoint on the *line* is not on the *segment*.** `Collinear` alone is not enough, and one of
  the two ranges is not enough either: on a vertical line every point passes the `x` test.
- **A segment's ends are not sorted.** Test both orders, `a.x <= p.x <= b.x` or
  `b.x <= p.x <= a.x`; in exec code each chain is two comparisons joined by `&&`.
- **Do not multiply two cross products.** Each can be close to 2^62 in size, so `o1 * o2` in the test
  `o1 * o2 < 0` overflows `i64`, and `i128` is banned. Compare the orientations (R9).
- **`den > 0`.** The natural denominator is a cross product or a difference of coordinates, and either
  can be negative. Negate all three numbers of the witness, and the equations with them (R3).
- **A segment of length zero** has both extents 0, so neither can be the denominator. Then the two
  points are equal and `den = 1` works. It also makes cross products 0 for points that are not on a
  common line, so "all four are 0" does not say that the segments have a direction.
- **One big `nonlinear_arith` step does not finish** (R2). If a check takes more than ten seconds,
  look for the step with the most variables and split it.
- **`t * (b - a)` with `a == b`** is 0, and usually the default solver knows it. In a long proof it
  can miss it. A `nonlinear_arith` step that lists `a == b` in its `requires` is reliable.
- **`common_point(…)` is not proved by its arithmetic.** Without the line `assert(is_common(…));` the
  error is "postcondition not satisfied" although every equation is known (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists\|x\| P(x)` | `assert(P(w));` with the witness `w` | R1 |
| multiply out or regroup a product | `assert(a * q == a * x + a * y) by (nonlinear_arith) requires q == x + y;` | R2 |
| negate an equation between products | `assert(-k * x == -k * y) by (nonlinear_arith) requires k * x == k * y;` | R3 |
| cancel a positive factor | `assert(a <= b) by (nonlinear_arith) requires k > 0, k * a <= k * b;` | R4 |
| bound a value part of the way from `a` to `b` | `assert(0 <= n * (b - a) <= k * (b - a)) by (nonlinear_arith) requires 0 <= n <= k, a <= b;` | R4 |
| signs from an equation | the same, with the weights' signs and the equation in `requires` | R5 |
| open a known `exists` | `let (i, j) = choose\|i: int, j: int\| #[trigger] P(i, j);` | R6 |
| a mirrored case | call the lemma with exchanged arguments, then the symmetry lemma | R7 |
| prove `!P` | `if P { … }` with a contradiction inside | R8 |
| compare two enum results | `match (f(x), g(y)) { (A, B) \| (B, A) => true, _ => false }` | R9 |
| `r <==> exists …` | a witness for each way of being true, and `if exists … { … }` for false | W1 |
| eliminate an unknown from two equations | cross-multiply and subtract, as one `nonlinear_arith` step | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
