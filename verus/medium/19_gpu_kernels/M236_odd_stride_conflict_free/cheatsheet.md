# M236 · Odd strides are conflict-free: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `int`, `u32`; spec `/`
and `%` on `int`; `forall` and `exists` with triggers, and proving an `exists` by mentioning its
trigger term at a witness (M229 R3). **New here:** the vstd lemma `lemma_mul_mod_noop_right` (R1);
`assert … by (bit_vector)` with `requires` (R2); naming `int` values as `u32` so the bit-vector
solver can take them (R3); `assert forall … implies … by { … }` (R4); refuting a `forall` with a
witness pair (R5); and the shared-memory model this topic uses: 32 banks of 4-byte words, word `w`
in bank `w % 32`, and a request is conflict-free when two lanes in the same bank always read the
same word (a broadcast). **Banned:** `nonlinear_arith` and the `nonlinear` attribute. One such call
proves the five-bit fact behind `lemma_odd`, so the exercise asks the bit-vector solver for it
instead (`./check` reports a banned name as FAIL).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M236` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing step: a lemma call (R1), a bit_vector assert (R2), the `assert forall` (R4), the witness (R5) |
| assertion failed, pointing at the conclusion of an `assert forall` | the block does not prove the conclusion for an arbitrary variable | the missing step inside the block |
| assertion failed (on a plain `assert`) | the fact is not known at that point | the step that would supply it, placed above the assert |
| bitvector assertion not satisfied | the bit-vector solver found values of the fixed-width variables, allowed by the assert's own `requires`, that make it false | restate the missing fact in the assert's `requires` (it does not see the context), or fix the fact |
| requires not satisfied (on a `by (bit_vector)` or `by (nonlinear_arith)` assert) | one of the assert's own `requires` is not known at that point | supply it first; often a cast's range (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | look at the `✘` part only |
| `note: automatically chose triggers for this expression` (not an error) | a `forall` or `assert forall` has no trigger annotation, and Verus picked one with low confidence | name the trigger yourself: `#[trigger]` on one term (R4), or `#![trigger t1, t2]` for a group, as `conflict_free` does |
| `banned for this problem: nonlinear_arith` (from `./check`) | the proof uses a banned name | use the bit-vector solver for the finite fact (R2, R3) |

In the trees Verus writes every parameter as `old(x)`, also for a by-value parameter: `old(s)` is
just `s`.

---

## Part 1 · `lemma_odd`

Statement: for a start word `base >= 0` and an odd stride `s >= 0`, the request in which lane `l`
reads word `word(base, l, s) = base + l * s` is conflict-free: two lanes `l1`, `l2` in `[0, 32)` with
`bank(word(base, l1, s)) == bank(word(base, l2, s))` read the same word. Why it holds: equal banks
mean `(l1 - l2) * s` is a multiple of 32. An odd `s` has no factor 2, so 32 divides `l1 - l2`, which
lies strictly between -32 and 32: `l1 == l2`. The verifier cannot run that argument for an unbounded
`s`, but after reducing `s` mod 32 every number involved has five bits, and the bit-vector solver
checks all their values.

### Reducing a factor mod m

**R1 · `lemma_mul_mod_noop_right(x, y, m);`** (vstd::arithmetic::div_mod, requires `0 < m`)
changes the **context**: afterwards `x * (y % m) % m == (x * y) % m` is known. `x * y` is a product
of two unknowns, an opaque number to the verifier, so it cannot reduce `y` inside it by itself.
`%` of a **sum** by a literal it does handle: once the product is reduced, adding the same `a` on
both sides needs no step (last probe). Placeholders: `chan(a) = a % 8`, `a x y: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(chan(x * y) == chan(x * (y % 8)));` | ✗ unknown |
| off R1 `lemma_mul_mod_noop_right(x, y, 8);` | ✗ postcondition `chan(x * y) == chan(x * (y % 8))` |
| probe `assert(chan(a + x * y) == chan(a + x * (y % 8)));` | ✓ known |

### The bit-vector solver

**R2 · `assert(F) by (bit_vector) requires A;`** adds `A` to the **goal list** (each a goal at that
point) and then proves the **goal** `F` with the bit-vector solver. Every variable in `F` is a
fixed-width integer (here `u32`), and the solver checks `F` for all their values allowed by `A`.
It sees **only** `A`: not the function's `requires`, not earlier facts. Afterwards `F` is known. The
ordinary SMT solver does not see that odd squares are 1 mod 8 (first probe); the bit-vector solver
does, once it is told the number is odd. Placeholders: `u: u32` with `u % 2 == 1`.

| Experiment | Verifier |
|---|---|
| probe `assert((u * u) % 8 == 1);` | ✗ unknown |
| probe `assert((u * u) % 8 == 1) by (bit_vector);` | ✗ unknown |
| off R2 `assert((u * u) % 8 == 1) by (bit_vector) requires u % 2 == 1;` | ✗ postcondition `(u * u) % 8 == 1` |

The second probe fails although `u % 2 == 1` is in the function's `requires`: without its own
`requires` the solver finds an even `u`. The message is "bitvector assertion not satisfied".

**R3 · `let u = x as u32;`** (with `x: int`) changes the **context**: when `0 <= x < 2^32` is
known, `u == x` is known (first probe). The bit-vector solver takes only fixed-width variables, so
an `int` fact goes through such names, and the bit_vector assert about `u` is then a fact about
`x`. A cast of an `int` that may lie outside the range has an unknown value, and the assert's
`requires` about `u` are then "requires not satisfied". Placeholders: `x: int` with `0 <= x < 8`
and `x % 2 == 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(u == x);` | ✓ known |
| probe `assert((x * x) % 8 == 1);` | ✗ unknown |
| off R3 `assert((u * u) % 8 == 1) by (bit_vector) requires u % 2 == 1;` | ✗ postcondition `(x * x) % 8 == 1` |

### A forall goal

**R4 · `assert forall|x| P(x) implies Q(x) by { … }`** changes the **context**. Inside the block `x`
is a fresh variable and `P(x)` is known (probe); the block must prove `Q(x)`. Afterwards
`forall|x| P(x) ==> Q(x)` is known, which proves an `ensures` of that shape. A lemma call needs a
particular `x`, and outside the block there is none. Write `implies`, not `==>`: with `==>` the
premise is not known inside. Like any `forall`, it needs a trigger: here `#[trigger]` marks one
term. With two variables and no single term that mentions both, give a group right after the
bound variables, `#![trigger t1, t2]`, as the frozen `conflict_free` does; with no annotation
Verus picks one itself and prints a note. Placeholders: `y: int`, `P(x)` is `0 <= x < 8`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= x < 8);` | ✓ known |
| off R4 `lemma_mul_mod_noop_right(x, y, 8);` | ✗ assertion `chan(x * y) == chan(x * (y % 8))` |

When the block fails, the error points at the `assert forall` line, at the conclusion `Q(x)`.

### Worked combination

**W1 · R1 + R3 + R2:** for any odd `y >= 0`, however large, `chan(chan(y) * y) == 1`. Reduce `y`
inside the product to `chan(y)` (R1), name `chan(y)` as a `u32` (R3: it lies in `[0, 8)`), and let
the bit-vector solver check odd squares (R2), with the oddness restated in its `requires`
(`chan(y) % 2 == y % 2` follows by itself, since both are `%` by a literal).

| Experiment | Verifier |
|---|---|
| off W1 `lemma_mul_mod_noop_right(chan(y), y, 8);` | ✗ postcondition `chan(chan(y) * y) == 1` |
| off W1 `assert((u * u) % 8 == 1) by (bit_vector) requires u % 2 == 1;` | ✗ postcondition `chan(chan(y) * y) == 1` |

The exercise runs the same three moves inside R4's block, for two lanes at once: one R1 call per
lane, three `u32` names, and a bit_vector fact about two products mod 32 instead of one square
mod 8. Which fact, and which `requires` it needs, is the part to work out.

## Part 2 · `lemma_even`

Statement: for `base >= 0` and an even stride `s > 0`, the request is **not** conflict-free: some
two lanes hit the same bank at different words (a real conflict, not a broadcast). A
matrix-transpose kernel stages a 32x32 tile in shared memory and the warp reads one column of it,
so the stride is the row length: 32 for an unpadded tile, which is even, and so the kernel pads
each row by one word (stride 33, odd: Part 1).

### Refuting a forall

**R5 · a goal `!forall|i, j| … ==> Q(i, j)`** is the **goal** "some pair breaks it". The verifier
never invents the pair: it tries only values at which the forall's trigger terms appear. An
`assert(…)` that mentions those terms at a pair changes the **context**: the pair is tried, and if
it breaks the forall the goal is proved. An assert about something else (the addresses alone, say)
adds no trigger term and does not help. Placeholders: `one_per_channel(p, d)`, "eight requests at
`p + i * d` use eight different channels", with trigger `chan(p + i * d), chan(p + j * d)`; the pair
`i = 0`, `j = 4` at stride 2. The probe shows that a fixed odd stride (3) needs no proof at all:
with literals everything is linear.

| Experiment | Verifier |
|---|---|
| probe `assert(one_per_channel(p, 3));` | ✓ known |
| off R5 `assert(chan(p + 0 * 2) == chan(p + 4 * 2));` | ✗ postcondition `!one_per_channel(p, 2)` |

In the exercise the stride `s` is a variable, so the pair must work for every even `s > 0`; once
both lanes are literals, `l * s` is linear again.

## Traps

- **`nonlinear_arith` is banned here.** It would prove the five-bit fact, which is why the card bans
  it: `./check` reports FAIL with `banned for this problem: nonlinear_arith`. Use a bit_vector assert
  (R2) on `u32` names (R3).
- **The bit-vector solver sees only its own `requires`** (R2). Facts from `lemma_odd`'s `requires`
  or from the `assert forall` premise (`l1 < 32`) are invisible to it. A missing one gives
  "bitvector assertion not satisfied", even though the fact is true in context.
- **A bit_vector assert takes fixed-width variables.** Name each `int` as a `u32` first (R3), and
  make sure its range is known, or the cast's value is unknown. `s` itself is unbounded, so name
  `s % 32`, not `s`.
- **Reduce the stride inside the product, not the product.** `lemma_mul_mod_noop_right(x, y, m)`
  reduces its **second** argument: `x * (y % m) % m == (x * y) % m` (R1). The `base +` part needs no
  lemma: `%` by the literal 32 of a sum is automatic.
- **The lanes may be equal.** In the `assert forall` block nothing says `l1 != l2`: state the
  bit-vector fact so that it holds for equal lanes too, or split on `l1 == l2`.
- **Refuting a forall needs the trigger terms at your pair** (R5). For `lemma_even`, an assert
  that only says the two words differ mentions no `bank(word(…))` term, and the error stays
  "postcondition not satisfied" on `!conflict_free(base, s)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| reduce `y` mod `m` inside `x * y` | `lemma_mul_mod_noop_right(x, y, m);` gives `x * (y % m) % m == (x * y) % m` | R1 |
| a fact about all values of small fixed-width numbers | `assert(F) by (bit_vector) requires A;` (sees only `A`) | R2 |
| hand an `int` to the bit-vector solver | `let u = x as u32;` with `0 <= x < 2^32` known, then `u == x` | R3 |
| prove `forall\|x\| P(x) ==> Q(x)` | `assert forall\|x\| P(x) implies Q(x) by { … }` | R4 |
| trigger for a two-variable `forall` | `forall\|i, j\| #![trigger t1, t2] …` (as in `conflict_free`) | R4 |
| prove `!forall\|i, j\| …` | `assert(…)` mentioning the trigger terms at a breaking pair | R5 |
| a fact about `int`s reduced mod `m` to small numbers | R1 per product, R3 per number, one R2 assert | W1 |
| bank of word `w`; lane `l`'s word | `bank(w) = w % 32`; `word(base, l, s) = base + l * s` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
