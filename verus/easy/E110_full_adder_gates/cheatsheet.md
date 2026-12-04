# E110 · Full adder from gates: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `bool`, `spec fn`, `proof fn`.
**New here:** the exec gates `^`, `&&`, `||`, `!` on `bool` and what the verifier knows about
them, a bit's number `b2n` and how the verifier checks an equation over bits, a tuple result, and
the topic's adder vocabulary: the sum bit, the carry in and the carry out.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E110` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `b2n` equation) | for at least one of the 8 input combinations, the returned bits do not add up to the inputs | write out the truth table row that breaks it (R1); usually a carry case is missing, or the pair is swapped (R3) |
| `clip(nat, …)` in the tree under an equation over `b2n` | Verus's way of writing a sum of `nat`s: the `int` sum, taken back to `nat`. For values `>= 0`, as here, it is the plain sum | nothing; read `clip(nat, x + y)` as `x + y` |
| no `✘` mark in the tree under the `b2n` equation | the clause is one arithmetic equation: there is no smaller part to blame | check the inputs by hand: all three 0, one 1, two 1s, three 1s |
| a tree with `✘` marks under a bool equation `r == (x ^ y)` | the bool equation split into parts; as for `<==>`, the marks do not say which input combination fails | check the gate expression row by row |
| assertion failed | the asserted fact is not known there | nothing: such a probe shows what is not known |

In the trees `old(x)` is the parameter `x` as it was passed in.

---

## Part 1 · `full_adder`

Statement: a wire carries one bit, a `bool`, and `b2n(x)` is its number: 1 for `true`, 0 for
`false`. A **full adder** adds three bits `a`, `b` and `cin` (the **carry in**, from the next
lower bit position) and returns `r = (sum, carry)`: `r.0` is the **sum bit** and `r.1` the
**carry out** (to the next higher position), with
`b2n(a) + b2n(b) + b2n(cin) == b2n(r.0) + 2 * b2n(r.1)`. The total is 0, 1, 2 or 3, so this
equation fixes both outputs for every input: any body that verifies is a full adder. Later
problems of this topic reuse `b2n` and the `(sum, carry)` order, and chain full adders over words
of bits (`Seq<bool>`, least significant bit first).

### Bits as numbers

**R1 · a call of a non-recursive spec fn** changes the **context**: `bit(x)` (the guide's
`b2n`) is known to be `if x { 1 } else { 0 }` wherever it appears. The solver also splits on the
value of every `bool` by itself, so an equation over bit values is checked for every combination
of its inputs, and a fact about the bools (here `x != y`) becomes a fact about the numbers. No
proof steps are needed for such an equation; the work is getting the bits right. Placeholders:
`x y: bool`, and `bit` returns `int` so that differences may be negative.

| Experiment | Verifier |
|---|---|
| off R1 `x != y,` | ✗ postcondition `bit(x) + bit(y) == 1,` |
| probe `assert(0 <= bit(x) <= 1);` | ✓ known |
| probe `assert(bit(x) == 1);` | ✗ unknown |

Without the `requires`, `x` and `y` may both be true (sum 2) or both false (sum 0).

### Gates

**R2 · the exec gates on `bool`** change the **goal**: `x ^ y` (XOR, true when the inputs
differ), `x && y` (AND), `x || y` (OR) and `!x` (NOT) each have their exact meaning, so a goal
about a gate expression is a fact about bools that the solver decides. In the guide, XOR is built
from OR, AND and NOT: "at least one, but not both". `^` on `bool` is the same as `!=`.
Placeholders: `x y: bool`, the wire `p`.

| Experiment | Verifier |
|---|---|
| off R2 `p = p && !(x && y);` | ✗ postcondition `r == (x ^ y),` · ✘ `old(x) ^ old(y)` |
| probe `assert((x ^ y) == (x != y));` | ✓ known |

Without the step `p` is `x || y`, which is wrong when both inputs are true.

### Two outputs

**R3 · a tuple result `-> (r: (A, B))`** changes the **goal list**: each `ensures` clause about
`r.0` or `r.1` is a goal at the return, and the body returns the pair `(e0, e1)`. The spec fixes
the order. Placeholders: `x y: bool`, `r.0` the AND and `r.1` the OR of them.

| Experiment | Verifier |
|---|---|
| probe `return (x \|\| y, x && y);` | ✗ postcondition `r.0 == (x && y),` · ✗ postcondition `r.1 == (x \|\| y),` · ✘ `r.0 == (old(x) && old(y))` |

The probe swaps the components and breaks both clauses. It sits above the real return, which it
makes unreachable; that is only a warning.

### Worked combinations

**W1 · R1 + R2 + R3:** a **half subtractor** computes `x - y` on two bits. It returns the
difference bit `d` (`r.0`) and the **borrow** (`r.1`), with
`bit(x) - bit(y) == bit(d) - 2 * bit(borrow)`. The difference is the XOR of the inputs (R2), and
the borrow is taken when `x` is 0 and `y` is 1. The equation over bits is checked for all four
inputs (R1), and the pair is returned in the spec's order (R3). The probe borrows the wrong way.

| Experiment | Verifier |
|---|---|
| off W1 `borrow = !x && y;` | ✗ postcondition `bit(x) - bit(y) == bit(r.0) - 2 * bit(r.1),` |
| probe `borrow = x && !y;` | ✗ postcondition `bit(x) - bit(y) == bit(r.0) - 2 * bit(r.1),` |

The exercise has the same shape with three inputs and a sum instead of a difference: one XOR wire
shared by both outputs, the other output built from AND and OR. Its body can return the pair
directly, with no `let mut`.

## Traps

- **The carry has two cases.** It is 1 when `a` and `b` both are, and also when exactly one of
  them is and `cin` is. `a && b` alone gives "postcondition not satisfied" (at `a = 1, b = 0,
  cin = 1`).
- **The order is (sum, carry).** `(carry, sum)` gives "postcondition not satisfied" (R3).
- **The sum is a three-way XOR.** `a ^ b ^ cin` is 1 for one or three 1s; `a ^ b` alone ignores
  the carry in.
- **`bool` is not a number in exec code.** `a + b` on two `bool`s is rustc error E0369, "cannot add
  `bool` to `bool`"; the numbers live in the spec, through `b2n`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bit's number in a spec | `b2n(x)`: `if x { 1 } else { 0 }`; known at every call | R1 |
| check an equation over bits | nothing: the solver tries every combination of the bools | R1 |
| XOR, AND, OR, NOT of wires | `x ^ y`, `x && y`, `x \|\| y`, `!x` (`x ^ y` is `x != y`) | R2 |
| name an intermediate wire | `let p = a ^ b;` | R2 |
| return two outputs | `-> (r: (bool, bool))`, body `(e0, e1)`, spec `r.0`, `r.1` | R3 |
| sum bit of a full adder | odd number of 1s among the inputs | Part 1 |
| carry out of a full adder | two or more 1s among the inputs | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
