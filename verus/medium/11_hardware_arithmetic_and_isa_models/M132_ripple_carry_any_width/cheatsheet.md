# M132 · Ripple-carry adder at any width: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `Seq` with `s[i]`,
`s.len()` and `s.drop_first()`, `if`/`else` in proofs. **New here:** induction by a recursive
`proof fn`, pairs (tuples) in spec code, `seq![x] + s` and extensionality (`=~=`), products of two
unknowns (`by (nonlinear_arith)` with `requires`, and stating a factor's value).

**The model (this topic's convention).** A word of any width is a `Seq<bool>`, **least significant
bit first**: `s[0]` is the 1s bit, `s[1]` the 2s bit. `b2n(x)` is 1 for `true` and 0 for `false`.
`val(s) = b2n(s[0]) + 2 * val(s.drop_first())` with `val(empty) = 0` is the number the bits stand
for, and `pow2(n)` is 2^n. `full_add(a, b, c)` is one full adder: the sum bit `a ^ b ^ c` (`^` on
`bool` is xor) and the carry, true when at least two of `a, b, c` are. `ripple(a, b, cin)` is the
circuit: n = `a.len()` full adders side by side, bit 0 first, each one's carry wired into the next.
The theorem says the circuit adds: `val(sum) + b2n(carry out) * 2^n == val(a) + val(b) + b2n(cin)`,
for every n. The carry-out term is what rules out "correct mod 2^n only".

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M132` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing fact: an induction call (R1), an `=~=` (R3), a product fact (R4, R5) |
| two postconditions fail at once, the length clause among them | nothing is known about the tails' result: the induction call is missing, or made with another carry | call the lemma on the tails with carry `c` (R1) |
| assertion failed on `assert(F) by (nonlinear_arith);` | `nonlinear_arith` sees only its own `requires`, not the facts around it | put the fact it needs (the unfolding of `pow2`) in its `requires` (R4) |
| requires not satisfied (on a `by (nonlinear_arith) requires A`) | `A` itself is not known at that point | prove `A` first, or check the indices in it |
| could not prove termination | the recursive call's argument is not shown to be shorter | call it on `a.drop_first()` inside the branch where `a.len() > 0` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `x as nat` as `clip(nat, x)`, and `old(a)` for the parameter `a` (a proof
fn's parameters never change, so `old(a)` is just `a`).

---

## Part 1 · `ripple_correct`

Statement: for bit sequences `a`, `b` of the same length n and a carry-in `cin`, the sum bits of
`ripple(a, b, cin)` have length n, and their value plus the carry out times 2^n is
`val(a) + val(b) + b2n(cin)`.

### Induction

**R1 · a proof fn that calls itself** on a smaller argument is a proof by induction. The call
`r1_ones_le(s.drop_first());` changes the **context**: after it, the lemma's own `ensures` for the
tail (the induction hypothesis) is known. `decreases s.len()` adds the goal that the tail is shorter,
which the branch `if s.len() > 0` gives. The branch with no call is the base case. Placeholders: the
guide's `ones(s)`, the number of true bits, which peels off the first element like `val`.

| Experiment | Verifier |
|---|---|
| probe `assert(ones(s.drop_first()) <= s.drop_first().len());` | ✗ unknown |
| off R1 `r1_ones_le(s.drop_first());` | ✗ postcondition `ones(s) <= s.len()` |

The probe sits before the call: there the hypothesis for the tail is not known yet.

### Naming the parts of a pair

**R2 · `let (x, y) = e;`** on a pair changes the **context**: `x` is `e.0` and `y` is `e.1`. In proof
code it names the parts of a spec fn's result, so later lines can talk about them. A recursive spec
fn that returns a pair unfolds one level like any other: `flip(s)` is known to be the pair built
from `flip(s.drop_first())`. In the exercise, `let (s, c) = full_add(...)` and
`let (rest, cout) = ripple(...)` copy `ripple`'s own body, so the names match what its unfolding
says. Placeholders: the guide's `flip(s)` = (s with every bit negated, how many bits of s are false).

| Experiment | Verifier |
|---|---|
| probe `assert(rest == flip(s.drop_first()).0);` | ✓ known |
| probe `assert(flip(s).0 == seq![!s[0]] + rest);` | ✓ known |
| probe `assert(flip(s).1 >= z);` | ✓ known |

### Unfolding a spec fn on `seq![x] + s`

**R3 · `assert((seq![x] + s).drop_first() =~= s);`** changes the **context**. `seq![x] + s` is `s`
with `x` put in front. To unfold `ones` (or `val`) on it, the verifier needs "drop the first element
and you get `s` back". It does not see that by itself. `=~=` makes it compare the two sequences
element by element (extensionality), and afterwards the unfolding reaches `ones(s)`. The first
element itself is known without help. Placeholders: `x: bool`, `s: Seq<bool>`.

| Experiment | Verifier |
|---|---|
| probe `assert((seq![x] + s)[0] == x);` | ✓ known |
| off R3 `assert((seq![x] + s).drop_first() =~= s);` | ✗ postcondition `ones(seq![x] + s) == (if x { 1nat } else { 0nat }) + ones(s)` |

### Products of two unknowns

**R4 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved by a
solver that knows how to regroup products, from `A` alone. The verifier's ordinary arithmetic does
not regroup and reorder a product of two unknowns: `k * pow3(n) == 3 * (k * pow3(n - 1))` needs
`k * (3 * q) == 3 * (k * q)` (associativity and commutativity), even though
`pow3(n) == 3 * pow3(n - 1)` is known. `nonlinear_arith` does regroup, but it sees only
its own `requires`, so the unfolding goes there. Placeholders: the guide's `pow3(n)` = 3^n,
`k n: nat` with `n > 0`, `m = n - 1`. In the exercise the product is `b2n(cout) * pow2(a.len())`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(n) == 3 * pow3(m));` | ✓ known |
| probe `assert(k * pow3(n) == 3 * (k * pow3(m))) by (nonlinear_arith);` | ✗ unknown |
| off R4 `assert(k * pow3(n) == 3 * (k * pow3(m))) by (nonlinear_arith) requires pow3(n) == 3 * pow3(m);` | ✗ postcondition `k * pow3(n) + 1 == 3 * (k * pow3((n - 1) as nat)) + 1` |

**R5 · `assert(pow3(n) == 1);`** (the value of a factor) changes the **context**. Even when a
factor's value is provable (`n == 0`, so `pow3(n)` unfolds to 1), the verifier does not use it inside
the product `k * pow3(n)` by itself. Asserting the factor's value puts it where the arithmetic uses
it. Write the factor exactly as it appears in the product (`pow3(n)`, not `pow3(0)`): that form
works every time. The literal form sometimes works too (in this function, and `pow2(0)` in the
exercise's step-first base), but in W2's base case `assert(pow3(0) == 1);` is not enough.
Placeholders: `k n: nat` with `n == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(0) == 1);` | ✓ known |
| off R5 `assert(pow3(n) == 1);` | ✗ postcondition `k <= k * pow3(n)` |

The exercise, in the SKELETON's order (base case first), does not need R5. It needs R5 if you put
the step first: see Traps.

### Worked combinations

**W1 · R1 + R2 + R3:** two facts about `flip`, by induction on `s`, base case first as in `flip`
itself. Step: name the tail's result (R2), call the lemma on the tail (R1), then drop the front of
the result to unfold `ones` on it (R3). This is the exercise's shape without the arithmetic.

| Experiment | Verifier |
|---|---|
| off W1 `w1_flip(s.drop_first());` | ✗ postcondition `flip(s).0.len() == s.len()` · ✗ postcondition `ones(flip(s).0) == flip(s).1` · ✘ `flip(old(s)).0.len() == old(s).len()` · ✘ `ones(flip(old(s)).0) == flip(old(s)).1` |
| off W1 `assert((seq![!s[0]] + rest).drop_first() =~= rest);` | ✗ postcondition `ones(flip(s).0) == flip(s).1` · ✘ `ones(flip(old(s)).0) == flip(old(s)).1` |

Without the call both clauses fail, the length one too: nothing is known about the tail.

**W2 · R1 + R4 + R5:** `k <= k * 3^n` by induction on `n`. Step: the hypothesis for `n - 1` (R1),
then regroup `k * pow3(n)` (R4). Base: the value of the factor `pow3(n)` (R5).

| Experiment | Verifier |
|---|---|
| off W2 `w2_grow(k, m);` | ✗ postcondition `k <= k * pow3(n)` |
| off W2 `assert(k * pow3(n) == 3 * (k * pow3(m))) by (nonlinear_arith) requires pow3(n) == 3 * pow3(m);` | ✗ postcondition `k <= k * pow3(n)` |
| off W2 `assert(pow3(n) == 1);` | ✗ postcondition `k <= k * pow3(n)` |

The exercise is W1's shape (base first) with W2's regrouping step added to the step case.

## Traps

- **The induction call takes the new carry.** The hypothesis you need is about the tails with
  carry `c`, the carry out of bit 0, not `cin`: `ripple_correct(a.drop_first(), b.drop_first(), c)`.
  With `cin` there, both clauses fail, the length one too.
- **`val` does not unfold on `seq![s] + rest` by itself** (R3). Without the `=~=` step the value
  clause fails, even though it is true.
- **`nonlinear_arith` is blind to its surroundings** (R4). `pow2(a.len() as nat) == 2 * pow2(m)` is
  known in the step, but the solver behind `by (nonlinear_arith)` sees only its own `requires`.
- **Products of two unknowns make the outcome depend on the proof's shape.** Measured on this
  exercise: with the base case first (the SKELETON), the base needs nothing and the step needs the
  R4 regrouping. With the step first, `if a.len() > 0 { … } else { … }` (the shape of R1 and W2),
  the step verifies without R4, but the base fails until you add `assert(pow2(a.len() as nat) == 1);`
  (R5). Giving the verifier every product fact (R4 in the step, R5 in the base) works in both.
- **The full adder needs no proof.** `b2n(a[0]) + b2n(b[0]) + b2n(cin) == b2n(s) + 2 * b2n(c)` is
  eight cases of three bits, and the verifier checks them itself.
- **`a.len()` is an `int` in spec code;** `pow2` takes a `nat`. Write `pow2(a.len() as nat)`, and
  `(a.len() - 1) as nat` for n - 1.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence | `decreases s.len()` and, where `s.len() > 0`, `lemma(s.drop_first(), …);` | R1 |
| name the parts of a pair | `let (rest, cout) = ripple(a.drop_first(), b.drop_first(), c);` | R2 |
| unfold a first-element spec fn on `seq![x] + s` | `assert((seq![x] + s).drop_first() =~= s);` | R3 |
| regroup `k * p` where `p == 2 * q` | `assert(k * p == 2 * (k * q)) by (nonlinear_arith) requires p == 2 * q;` | R4 |
| a factor's value inside a product | `assert(pow2(a.len() as nat) == 1);` | R5 |
| the carry-out term in the step | `b2n(cout) * pow2(n) == 2 * (b2n(cout) * pow2(n - 1))` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
