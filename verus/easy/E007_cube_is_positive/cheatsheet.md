# E007 · Cube is positive: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `assert`, `int`. **New here:**
calling a lemma (a `proof fn`) to add its `ensures` as a fact, lemma arguments that are
expressions, and how `*` groups (`x * y * z` is `(x * y) * z`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E007` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call whose `ensures` is that clause (R1) |
| precondition not satisfied, pointing at a lemma call and at the lemma's `requires` clause (`failed precondition`) | at the call, the verifier does not know that `requires` clause for these arguments | an earlier lemma call or fact that gives it (W1), or call the lemma on other arguments (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the tree of a failed precondition the lemma's parameters are replaced by the call's arguments.
An argument that is an expression (such as `x * x`) appears as `tmp%`, a temporary holding its
value: `tmp% > 0 ✘` at the call `lemma_mul_pos(x * x, x)` means "`x * x > 0` is not known". In a
failed postcondition `old(x)` is the parameter `x`.

---

## Part 1 · `cube_pos`

Statement: for every integer `x > 0`, `x * x * x > 0`. The provided lemma `lemma_mul_pos(x, y)`
requires `x > 0` and `y > 0` and ensures `x * y > 0`. The verifier knows that `*` is commutative
(`x * y == y * x`), but it does not prove inequalities about a product of variables by itself
(nonlinear arithmetic): `x * x > 0` from `x > 0` is already out of its reach, so every product
inequality here comes from a lemma call.

### Calling a lemma

**R1 · a lemma call `lemma_mul_le(x, 5, z);`** changes the **context** and adds a **goal**. The
lemma's parameters are replaced by the arguments (`a := x`, `b := 5`, `c := z`). Its `requires` at
those arguments become a goal at the call (`x <= 5`, `0 <= z`), and its `ensures` at those arguments
become known after the call (`x * z <= 5 * z`). A lemma is ghost code: the call runs nothing, it
only adds the fact. Placeholders: the guide's lemma `lemma_mul_le(a, b, c)`, which requires
`a <= b` and `0 <= c` and ensures `a * c <= b * c`; `x z: int` with `x <= 5`, `0 <= z`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * z <= 5 * z);` | ✗ unknown |
| off R1 `lemma_mul_le(x, 5, z);` | ✗ postcondition `x * z <= 5 * z,` |
| probe `lemma_mul_le(x, 4, z);` | ✗ precondition `a <= b,` · ✘ `x <= 4` |

The first probe sits before the call: the fact is not known until the lemma adds it. The last
probe calls the lemma with an argument for which its `requires` is not known (`x <= 4`): the error
points at the call and at the `requires` clause, and the tree shows the clause at the arguments.

### Grouping of `*`

**R2 · `p * q * r` means `(p * q) * r`**, which decides the **context** a call adds: `*` groups to
the left, so a lemma about a product `a * c` gives a fact about `p * q * r` when called with
`a := p * q`, `c := r`. A lemma argument may be any expression. The verifier knows that `*` is
**commutative** (swapping two factors is fine: `(p * q) * r` is `r * (p * q)`), but not that it is
**associative**: it does not regroup `(p * q) * r` as `p * (q * r)`, so the call must follow the
grouping. (Inside `%`, or with a quotient such as `x / d` as a factor, even a swap can need a lemma:
M229.)
Placeholders: `lemma_mul_le` as in R1; `p q r: int` with `p * q <= 10`, `0 <= r`.

| Experiment | Verifier |
|---|---|
| probe `assert(p * q * r == r * (p * q));` | ✓ known |
| probe `assert(p * q * r == p * (q * r));` | ✗ unknown |
| off R2 `lemma_mul_le(p * q, 10, r);` | ✗ postcondition `p * q * r <= 10 * r,` |
| probe `lemma_mul_le(p, 10, q * r);` | ✗ precondition `a <= b,` · ✘ `p <= 10` · ✘ `0 <= tmp%` |

The first probe swaps the two factors `p * q` and `r`: known. The second regroups three
factors: unknown. The last probe groups the other way, `p * (q * r)`: its `requires` would be
`p <= 10` and `0 <= q * r` (the `tmp%`), and neither is known.

### Worked combinations

**W1 · R1 + R2:** two calls in a row, where the first call's `ensures` is what the second call's
`requires` needs. From `x <= y`, `lemma_mul_le(x, y, z)` gives `x * z <= y * z`; the second call, on
the products `x * z` and `y * z` (R2), multiplies that by `w`, which is the goal
`x * z * w <= y * z * w`.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_mul_le(x, y, z);` | ✗ precondition `a <= b,` · ✘ `tmp% <= tmp%` |
| probe `assert(x * z <= y * z);` | ✓ known |
| off W1 `lemma_mul_le(x * z, y * z, w);` | ✗ postcondition `x * z * w <= y * z * w,` |

Without the first call, the second call's `requires` `a <= b` at `a := x * z`, `b := y * z` is not
known: the tree writes both arguments as `tmp%`. The probe, between the calls, shows the first
call's fact.

The exercise is W1's shape with `lemma_mul_pos`: a first call that makes the inner product's fact
known, and a second call on the outer product.

## Traps

- **The verifier does not prove inequalities about products on its own** (nonlinear arithmetic).
  Even `x * x > 0` from `x > 0` is not known: every product inequality comes from a lemma call (R1).
- **`x * x * x` is `(x * x) * x`** (R2). Swapping two factors is fine: the verifier knows `*` is
  commutative, so `x * (x * x)` is the same term and `lemma_mul_pos(x, x * x)` works as well as
  `lemma_mul_pos(x * x, x)`. What fails is regrouping different factors: a fact about
  `p * (q * r)` says nothing about `(p * q) * r` (R2's probe), because associativity is not known.
- **A lemma's `requires` must be known at the call.** The second call needs `x * x > 0`, which only
  the first call provides, so the order of the calls matters (W1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma's `ensures` as a fact here | `lemma_name(arg1, arg2);` inside the proof | R1 |
| check what a call must pay | the lemma's `requires`, with its parameters replaced by the arguments | R1 |
| a fact about `x * y * z` | a lemma about `a * b` with `a := x * y`, `b := z` | R2 |
| a `requires` of the next call | an earlier call whose `ensures` is that clause | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
