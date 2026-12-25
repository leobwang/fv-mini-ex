# M280 · Unbiased bounded draw by rejection: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (**W1**: **w1_…**).
Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Option`, `Vec`,
`spec fn`, `proof fn`, `int` arithmetic in spec code, `forall`/`exists`; a `spec fn` that applies a step
`k` times (E148). **New here:** wrapping subtraction; `%` by a variable and the `vstd` lemmas about it; an
invariant that remembers all passes so far; a witness for an `exists` at an early return.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M280` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on a clause with `%` | the verifier knows too little about this remainder by a variable | a `div_mod` lemma before that line (R2, R6, R7) |
| postcondition not satisfied … at this exit | the `ensures` fails at the `return` marked there; other returns may be fine | for an `exists`: name the witness (R5) |
| assertion failed, with a ✔/✘ tree | the asserted predicate split into its parts; `✘` is the part not proved | look at the `✘` part: the wrong index, or a missing invariant (R3, R4) |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for `i + 1` | another fact the loop has forgotten (R4), or the comparison is off by one |
| possible arithmetic underflow/overflow | an exec `+`, `-` or `*` may leave its type's range | a wrapping operation, if going round is intended (R1) |
| possible division by zero | the divisor of an exec `/` or `%` is not known to be nonzero | inside a loop: restate `n >= 1` in the invariant |
| type annotations needed (E0282) at a literal | Verus cannot tell which number type a literal in spec code has | add the suffix: `0x1_0000_0000int` |

In the trees Verus writes `old(self)` as `mut_ref_current(old(self))`, `final(self)` as
`mut_ref_future(old(self))`, `(i + 1) as nat` as `clip(nat, i + 1)`, unnamed values as `tmp%`, and
literals in decimal (`4294967296` is `2^32`).

---

## Part 1 · `rejection_threshold`

Statement: return `2^32 % n`, the number of raw values that must be rejected so that the rest divides
evenly into `n` remainders. `threshold(n)` is an `int` in the spec, where `2^32` is an ordinary number. In
exec code `2^32` does not fit in a `u32`, and wider types are banned. So find a `u32` that has the same
remainder modulo `n`.

### Going round on purpose

**R1 · `x.wrapping_sub(y)`** changes the **goal list** and the **context**. `x - y` on unsigned integers
has an overflow goal, `0 <= x - y`. `wrapping_sub` has none, and its value is known: `x - y` when that is
`>= 0`, otherwise `x - y` plus 2 to the number of bits. Placeholders: `p: u8`, `d: u8` with `p < d`, so the
result is `256 + p - d`.

| Experiment | Verifier |
|---|---|
| probe `let bad = p - d;` | ✗ overflow `let bad = p - d;` · ✘ `0 <= p - d` |
| off R1 `r = r.wrapping_sub(d);` | ✗ postcondition `r == 256 + p - d` |
| probe `assert(r == p - d);` | ✗ unknown |

### Remainders by a variable

**R2 · `lemma_mod_sub_multiples_vanish(b, m);`** changes the **context**: `(b - m) % m == b % m` is known,
that is, the remainder does not change when the divisor is taken away once. When `m` is a variable, the
verifier knows little more than the range `0 <= b % m < m`. This fact, like most others about `%`, comes
from a lemma in `vstd::arithmetic::div_mod`. In an exec `fn` the call stands in a `proof { … }` block. Placeholders:
`b: int`, `m: int` with `m > 0`; machine integers are passed as `n as int`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= b % m < m);` | ✓ known |
| probe `assert((b - m) % m == b % m);` | ✗ unknown |
| off R2 `lemma_mod_sub_multiples_vanish(b, m);` | ✗ postcondition `(b - m) % m == b % m` |

---

## Part 2 · `draw_below`

Statement: draw raw values, at most `max_tries` of them, until one is accepted (`>= threshold(n)`), and
return it modulo `n`. `stream(seed, k)` is the `k`-th value drawn, `k = 1, 2, …`. `all_rejected(seed, n, k)`
says that the first `k` are too small. `first_accepted(seed, n, k)` says that the `k`-th is accepted and
all before it are not, so there is at most one such `k`. `Some(x)` needs that `k` to exist, `x` to be that
value modulo `n`, and the state to be that value. `None` needs `all_rejected` for all `max_tries` draws, so
giving up early does not verify.

### Where the loop stands

**R3 · `invariant l.b == level(old(l).b, i as nat)`** changes the **goal list**: "the state is the start
state after `i` steps" is proved at `i = 0`, kept by each pass, and at `i = n` it is the postcondition. The
body does one step, and the verifier unfolds the iterate by one step without help. `old(l)` is the lamp at
the start of the function, not of the pass. Placeholders: `l: &mut Lamp` with brightness `b`,
`level(b0, k)` the brightness after `k` ticks from `b0`.

| Experiment | Verifier |
|---|---|
| off R3 `l.b == level(old(l).b, i as nat),` | ✗ postcondition `final(l).b == level(old(l).b, n as nat)` |
| probe `assert(l.b == level(old(l).b, (i + 1) as nat));` | ✓ known |

### What the loop remembers

**R4 · `invariant forall|k: int| 0 <= k < i ==> P(k)`** changes the **context**: it is the loop's memory of
the passes that did not return. In pass `i` the branch not taken adds `P(i)`. A loop also forgets the
`requires` and the value of every variable computed before it, so what `top` stands for is an invariant
too. Placeholders: `v: &Vec<u32>`, a bound `m >= 1`, `top` computed as `m - 1`, `P(k)` is `v[k] < m`.

| Experiment | Verifier |
|---|---|
| off R4 `top == m - 1,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] < m` |
| off R4 `forall\|k: int\| 0 <= k < i ==> v[k] < m,` | ✗ postcondition `r ==> forall\|k: int\| 0 <= k < v.len() ==> v[k] < m` |
| probe `assert(v[i as int] < m);` | ✓ known |

In the exercise the `forall` is inside a frozen predicate. Use that predicate as the invariant.

### Which one it was

**R5 · `assert(P(w));` before the `return`** changes the **context**: `P(w)` is known, and it proves the
postcondition `exists|k| P(k)`. The verifier does not search for the witness `w`. It uses only values `w`
for which the term marked `#[trigger]` already occurs. Here that term is `dark_at(…, w)`. The same fact
written out, `level(…) < limit`, is known but is not that term. Placeholders:
`dark_at(b0, limit, k)`: after `k` ticks the brightness is below `limit`.

| Experiment | Verifier |
|---|---|
| probe `assert(level(old(l).b, i as nat) < limit);` | ✓ known |
| probe `assert(dark_at(old(l).b, limit, n as nat));` | ✗ unknown |
| off R5 `assert(dark_at(old(l).b, limit, i as nat));` | ✗ postcondition `r ==> exists\|k: nat\| k <= n && #[trigger] dark_at(old(l).b, limit, k)` |

### Worked combination

**W1 · R3 + R4:** the number of the first tick at which the lamp is dark. Two invariants: where the lamp is
(R3), and that it was not dark earlier (R4). Each arm of `match r` in the `ensures` is a goal only at the
returns that give that value. Placeholders: `l: &mut Lamp`, `limit`, at most `n` looks.

| Experiment | Verifier |
|---|---|
| off W1 `l.b == level(old(l).b, i as nat),` | ✗ postcondition `return Some(i);` · ✗ invariant maintained `forall\|j: nat\| j < i ==> #[trigger] level(old(l).b, j) >= limit` · ✗ postcondition `None` |
| off W1 `forall\|j: nat\| j < i ==> #[trigger] level(old(l).b, j) >= limit,` | ✗ postcondition `return Some(i);` · ✗ postcondition `None` |
| probe `assert(level(old(l).b, i as nat) >= limit);` | ✓ known |

In these rows `return Some(i);` and `None` are the returns at which the postcondition fails.

The exercise differs in three ways. It draws first and compares afterwards, which shifts the number of the
draw. It returns the value and not the number, so its postcondition is an `exists` (R5). And it compares
with a value computed before the loop (R4).

---

## Part 3 · `accept_zone_whole_cycles`

Statement: `2^32 - threshold(n)`, the number of accepted raw values, is a multiple of `n`. The accepted
values are the consecutive numbers `threshold(n) ..= 2^32 - 1`, so they go through the remainders
`0 .. n-1` a whole number of times.

### Quotient and remainder

**R6 · `lemma_fundamental_div_mod(b, m);`** changes the **context**: `b == m * (b / m) + b % m` is known.
This equation connects `/` and `%`. For a literal divisor the verifier uses it by itself, for a variable one
it does not. Placeholders: `b >= 0` eggs, boxes of `m > 0`, so `b / m` full boxes.

| Experiment | Verifier |
|---|---|
| off R6 `lemma_fundamental_div_mod(b, m);` | ✗ postcondition `m * (b / m) <= b` |
| probe `assert(b - m * (b / m) == b % m);` | ✓ known |

Name the quotient (`let q = b / m;`) and assert the equation in the form the next step needs. The verifier
may find it alone, but an explicit equation keeps the proof from depending on that.

**R7 · `lemma_mod_multiples_basic(q, m);`** changes the **context**: `(q * m) % m == 0` is known. The first
argument is the factor, the second the divisor. Placeholders: `q: int`, `m: int` with `m > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert((q * m) % m == 0);` | ✗ unknown |
| off R7 `lemma_mod_multiples_basic(q, m);` | ✗ postcondition `(q * m) % m == 0` |

## Traps

- **`0 - n` on `u32` is an overflow error**, not a wrapped value. Write `wrapping_sub` (R1).
- **Draw numbers start at 1.** In pass `i` of `for i in 0..max_tries` the draw has number `i + 1`, and
  after it the state is `stream(…, (i + 1) as nat)`.
- **A raw value equal to the threshold is accepted**: `>=`, not `>`.
- **The state moves on rejected draws too**, and on `None` it has moved `max_tries` times.
- **`old(self)` in an invariant is the generator at the start of `draw_below`**, not at the start of the pass.
- **A literal such as `0x1_0000_0000` alone on the left of `/` or `%`** gives "type annotations needed".
  Write `0x1_0000_0000int`.
- **A proof about `%` that passes without its equation can fail after an unrelated edit.** Keep the
  explicit `assert` (R6).
- **Unbiased is about the raw values.** The lemma counts all `2^32` of them. From a nonzero state xorshift32
  never returns 0, so over its full period the remainder 0 comes up once less when `threshold(n)` is 0 (`n`
  a power of two). For every other `n`, 0 is among the rejected values and nothing changes.
- **State 0 is stuck.** `xs(0) == 0` (E148 is this step on its own), so every draw from it is 0: `Some(0)` at the first try when `n` is a
  power of two, `None` for every other `n` (and always `None` when `max_tries` is 0). The contract allows
  this start; a real generator is seeded with a nonzero state.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| subtract and go round below 0 | `x.wrapping_sub(y)` | R1 |
| a lemma inside exec code | `proof { lemma_…(b, n as int); }` | R2 |
| the remainder after taking the divisor away once | `lemma_mod_sub_multiples_vanish(b, m);` | R2 |
| the state after `i` steps | `invariant l.b == level(old(l).b, i as nat)` | R3 |
| a value computed before the loop | restate what it stands for in the invariant | R4 |
| nothing found so far | `invariant forall\|k: int\| 0 <= k < i ==> …` | R4 |
| prove `exists\|k\| P(k)` at a return | `assert(P(w));` just before it | R5 |
| `b == m * (b / m) + b % m` | `lemma_fundamental_div_mod(b, m);` | R6 |
| `(q * m) % m == 0` | `lemma_mod_multiples_basic(q, m);` | R7 |
| the first hit within a budget | R3 + R4, and `return` in the branch | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
