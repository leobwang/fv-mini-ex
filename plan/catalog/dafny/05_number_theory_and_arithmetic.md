# Dafny 05 · Number theory and arithmetic

Catalog section for `dafny/medium|hard/05_number_theory_and_arithmetic/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (written by the topic pilot, BUILD_SPEC §8.1)

- **Shape: no state machine, channel, crash or leakage model.** The topic models one thing: Dafny's Euclidean `/` and `%`, with a positive divisor (`m > 0`, `m >= 2` or `d >= 1`) in every `requires` that uses them. Use int/nat only, never real or float. Every GOAL says "Integers only" and states the Euclidean-vs-C difference whenever `%` appears (`-7 / 3 == -3`, `-7 % 3 == 2`).
- **Shared text, copied verbatim** (catalog Modeling rules): `ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }` (it is not `%`, and `d` may be 0 or negative), `ghost predicate IsPrime(n: int) { n >= 2 && forall d :: 2 <= d < n ==> n % d != 0 }`, plus `Product`, `Coprime`, `Digits`, `Value` and `Val` exactly as the catalog gives them. Put a shared definition inside the `// BEGIN SPEC` region of the problem that first needs it, as E089 and E091 do.
- **Mod toolkit, exact names and signatures** (proved in `division_is_unique`):
  - `lemma MulLe(a: int, b: int, c: int) requires a <= b && c >= 0 ensures a * c <= b * c {}`
  - `DivModUnique(x, m, q, r)`: requires `m > 0 && 0 <= r < m && x == q * m + r`, ensures `x / m == q && x % m == r`
  - `ModAddMul(a, k, m)`: ensures `(a + k * m) % m == a % m`
  - `ModMul(a, b, m)`: ensures `(a * b) % m == ((a % m) * (b % m)) % m`
  - `DividesLinear(d, a, b, x, y)`, from `divides_linear_combination`.
  - A GIVEN copy of the toolkit must include `MulLe`, because `DivModUnique`'s proof calls it. Place the copy below `// GIVEN (proved in division_is_unique)`, outside the spec regions. The banner names the slug, never the ID.
- **File layout.** problem/solution have no `module` and no `import`. `Std` is unavailable: `import opened Std.Arithmetic.DivMod` gives "module Std does not exist". The parts come in this order:
  - header `// ID | Title | time | tags`, then `// GOAL`, then `// GUIDE` naming the entries Rn (and Wn);
  - one `/* SKELETON · <Lemma> */` directly above each spec lemma;
  - the `// BEGIN SPEC` / `// END SPEC` region;
  - the body;
  - the HINTS block H1–H3 at the end. H3 is near-complete code.
  - Helper lemmas the learner writes go above the spec lemma, outside the spec. Each solution has one `// WHY:` comment on the key step.
- **Guide file.** The guide is `module <ID>Guide { ... }`, with a "the guide's own objects" block, then Part R (one construct per entry, step marked `// ◀ Rk`, probes as `// ? `), then Part W. Leave Part W out when the exercise itself is the combination of the R entries (E090 does this). Placeholder objects the guide uses instead of the exercise's:
  - E089: `Reach(p, o, s)`, positions on a track, not divisors.
  - E090: other remainder ranges (`d .. 2d-1` and the balanced range), divisor named `d`, never the C range.
  - E091: `SevenFree(lo, hi)` and `AllRem1(n, hi)`, no primes.
  - M060: `MulLe`, used for `x / m <= x`, quotient monotonicity and `((x % m) * y) / m <= (x * y) / m`. It never proves uniqueness or the `%` of a sum.
  - Later guides must not prove the exercise's own fact (gcd, CRT, primality) on renamed variables.
- **SKELETON phrasing.** Number the steps; each step names what to do, not the arguments, with the entry refs right-aligned (`R2, W1`). End with a `Checkpoints.` paragraph that quotes exact verifier text: "Verification out of resource (L)", "a postcondition could not be proved on this return path" on `ensures …`, "assertion might not hold", "unresolved identifier: i". Every checkpoint must be probed at the learner limit. The learner confirmed all of M060's.
- **The learner found the M060 SKELETON plus guide R3 "almost spell out" the calls.** R3's `MulLe(y / m + 1, x / m, m)` is one renaming away from the solution's `MulLe(x / m + 1, q, m)`. In later mediums, keep the call arguments for H2/H3, and do not give a guide entry the exercise's call shape with renamed variables.
- **When several answers work, say so.** ModMul accepts more than one `k`: H3 uses `qa * b + ra * qb`, and the learner used `qa * qb * m + qa * rb + ra * qb`. Both verify. SKELETONs and hints must not suggest a unique witness, multiplier or helper.
- **Measured facts at 10M** (strict 5M for solutions; checker flags `--resource-limit N --cores 2`):
  - Known with no step: `x == (x / m) * m + x % m` and `0 <= x % m < m` for symbolic `m > 0`; the literals `-7 / 3 == -3` and `-7 % 3 == 2`; shifting the pair `q, r := q + 1, r - m` keeps the equation.
  - Not known: uniqueness (`x / m == q` runs out of resource, `x % m == r` gives "assertion might not hold"); `(x + m) % m == x % m` runs out of resource; `Divides(d, n) ==> n % d == 0` runs out of resource even with the witness named.
  - Witnesses for `exists`: the verifier checks small polynomial identities, such as `a * x + b * y == d * (i * x + j * y)`, by itself, but never invents the term. Witnesses for separate pieces do not combine into one.
  - Bounded `forall` with literal bounds: holding is checked automatically (`IsPrime(13)`, `IsPrime(97)` need no step). Refuting needs the trigger term `n % d` at a literal `d`. `assert 91 == 7 * 13;` does not help. "Even n > 2 is not prime" verifies with an empty body because its `requires` mentions `n % 2`. Such statements must never be spec regions; use them as passing probes.
  - Nonlinear facts: an inline `assert 1 * (x / m) <= m * (x / m);` runs out of resource. `MulLe` on bare variables verifies with an empty body. The order forms `(q + 1) * m <= (x / m) * m` happen to verify inline. The subtraction form `(q - x / m) * m >= m` runs out of resource. Only the subtraction form was tested on its own; probe any other inline claim one at a time before a Trap states it.
  - A decomposition `assert a * b == ra * rb + k * m;` checks `k`: a wrong `k` gives "assertion might not hold", which tells the learner more than "out of resource".
- **Traps every cheatsheet in the topic repeats:**
  - "Out of resource" is the expected first error and does not mean the statement is false. The fix is one nonlinear fact per lemma, a case split, or a regrouping assert.
  - Euclidean, not truncating.
  - A positive divisor in every `requires`.
  - A passing `assert` becomes a known fact for the lines after it, so run probes one at a time.
  - "Could not be proved" does not mean false.
- **Cheatsheet sections, in order:** Assumed / New here, How to read an entry, Reading the verifier output, one Part per lemma (each R entry with its Placeholders sentence and its experiment table), Traps, and a final `## Cheatsheet` table with columns Need / Write / Entry.
- **Learner friction to avoid:**
  - Every guide's HOW TO USE block must include M060's scratch-file line. `tools/check-file` rejects paths outside a problem folder. The line must use the checker's exact flags, `--resource-limit 10000000 --cores 2`; M060's line currently says `--cores 1`, so fix it to match.
  - Learner runs must strip the HINTS block before the agent opens `problem.dfy`. In this run, `cat`-ing the file printed H1–H3 before any solving.


**Scope:** Dafny topic 05 is about verified number theory and integer arithmetic. It covers divisibility and Euclidean division, gcd with Bezout certificates, modular inverse, the Chinese remainder theorem (CRT), primality (trial division, the sieve, existence and uniqueness of prime factorization), Fibonacci and powers (the absorbed M06/M07), fixed-width numerics (newtype ranges, bv8), multi-digit (bignum) arithmetic on digit sequences, and Montgomery reduction. Boundaries: binary, base64 and UTF-8 encodings, and M42, stay in topic 07 (strings, parsing, encodings). Gate-level adders, ISA flags and caches belong to topic 10 (computer architecture). Generic proof engineering, including fast-doubling Fibonacci (topic 01 H006 in the catalog), stays in topic 01. Bignums here are about carry, borrow and normalization invariants, not serialization.

**Libraries and features:** Only the Dafny 4.11.0 core language: int/nat, Euclidean / and %, seq<nat>/seq<bool>/seq<int>, a user-defined datatype Option<T>, newtype with a range, bv8, ghost function and ghost predicate, lemmas with out-parameters (lemma ... returns), :| (also with several variables), forall statements, {:induction false}, and lexicographic decreases. The Dafny standard library (Std.Arithmetic etc.) is NOT available, because tools/check.py runs `dafny verify --resource-limit N --cores 2 file` without --standard-libraries. No real or float anywhere.

**Modeling rules** (every problem in this topic states these):

- Integers only (int/nat), never real or float. Fixed-width words come only as `newtype u8 = x: int | 0 <= x < 256` (M29) or as pure bvN reasoning (M30). Never state a spec that mixes bvN and int (`x as int` on a bv8): the bv2int bridge runs out of resource even for `(x + y) as int == (x as int + y as int) % 256`.
- Every spec function or predicate that a METHOD's ensures mentions is `ghost` (ghost function Fib, Pow in M07, ghost predicate IsPrime, ghost function Value/Val/Sum). Otherwise exec code meets `ensures f == Fib(n)` with `f := Fib(n)`. Exceptions: (a) functions that only lemmas mention (M43's SumTo/SumCubes, Product, Prod, Pow inside bignum lemmas) may stay compiled; (b) the one frozen algorithm (the functional sieve) is an ordinary compiled function inside the spec region, and the learner proves a lemma about it.
- Shared definitions, with identical text in every problem that uses them: `ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }`; `ghost predicate IsPrime(n: int) { n >= 2 && forall d :: 2 <= d < n ==> n % d != 0 }`; `function Product(s: seq<nat>): nat { if |s| == 0 then 1 else Product(s[..|s|-1]) * s[|s|-1] }` (prefix recursion, peeling the LAST element). Coprimality is a Bezout certificate: either explicit parameters with `m * u + n * v == 1`, or `ghost predicate Coprime(a: int, b: int) { exists u, v :: a * u + b * v == 1 }`.
- Division semantics are Dafny's Euclidean / and %. Every spec that uses % or / has a positive divisor in its requires (m > 0, m >= 2, d >= 1).
- No Std library. The learner proves the mod toolkit (DivModUnique, ModAddMul, ModMul) in division_is_unique. A later problem that needs proved code from an earlier problem ships it already proved, below a `// GIVEN (proved in <slug>)` banner outside the spec regions. Reference the slug, not the ID, because the densify passes renumber IDs. The GIVEN pieces are: the toolkit; DividesLinear (divides_linear_combination); ExtGcd (extended_euclid); Crt2 (crt_two_moduli); EuclidLemma (crt_uniqueness); SqrtCutoff (trial_division); ValuePrefix and ValueBound (bignum_add_subtract); and BezoutExists, the lemma form of ExtGcd, which the author proves (banner `// GIVEN (proved here: lemma form of extended_euclid)`), because lemmas cannot call methods. GIVEN code never contains the problem's own answer.
- Bignums are seq<nat> digit sequences with an explicit base parameter B >= 2 and `ghost predicate Digits(s: seq<nat>, B: nat) { forall i :: 0 <= i < |s| ==> s[i] < B }`. Add, subtract and multiply use the little-endian `ghost function Value(s: seq<nat>, B: nat): nat { if |s| == 0 then 0 else s[0] + B * Value(s[1..], B) }` with the compiled `function Pow(b: nat, e: nat): nat`. Short division uses the big-endian `ghost function Val(s, B) = if |s| == 0 then 0 else Val(s[..|s|-1], B) * B + s[|s|-1]`. Each problem states in its GOAL which one it uses.
- When the lesson is one specific algorithm and a simpler algorithm satisfies the same input/output spec (the sieve vs per-number trial division), the algorithm is frozen as a function in the spec region and the learner proves a correctness lemma about it. Specs never claim complexity, because the verifier cannot check it; where only the structure carries the lesson (M07 squaring), the GOAL says so.
- Solutions must pass at the 5M resource limit. Observed throughout: a monolithic nonlinear proof runs out of resource, and the same proof passes once each nonlinear fact sits in its own small variables-only lemma (Split, AddStep, Mono, MulLt). SKELETONs and hints steer the learner to 'one nonlinear fact per lemma', and the GOAL warns that 'out of resource' is the expected first error.
- Stub failure: spec lemmas that Dafny might prove by automatic induction carry {:induction false}. Several stubs fail with 'out of resource' instead of a postcondition error. That counts as failing, and the solution must still pass at 5M.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E089 | Common divisors divide linear combinations | easy | 2-3 min |  |
| E090 | C-style truncated division | easy | 2-3 min |  |
| E091 | A composite witness | easy | 1-2 min |  |
| M054 | Fibonacci | medium | 5-8 min | M06 |
| M055 | Integer square root | medium | 5-10 min | M08 |
| M056 | Fast exponentiation | medium | 15-20 min | M07 |
| M057 | Sum of cubes | medium | 15-20 min | M43 |
| M058 | Byte newtype | medium | 8-12 min | M29 |
| M059 | Bit tricks | medium | 8-12 min | M30 |
| M060 | Euclidean division is unique (mod toolkit) | medium | 15-20 min |  |
| M061 | GCD by Euclid | medium | 15-20 min | M09 |
| M062 | Extended Euclid (Bezout coefficients) | medium | 15-20 min |  |
| M063 | Modular inverse | medium | 15-20 min |  |
| M064 | Chinese remainder: construct the solution | medium | 10-15 min |  |
| M065 | Euclid's lemma and CRT uniqueness | medium | 15-20 min |  |
| M066 | Trial division up to sqrt(n) | medium | 15-20 min |  |
| M067 | Short division of a bignum | medium | 15-20 min |  |
| H032 | Prime factorization by trial division | hard | 45-90 min |  |
| H033 | Uniqueness of prime factorization | hard | 60-120 min |  |
| H034 | Sieve of Eratosthenes | hard | 60-90 min |  |
| H035 | Chinese remainder for k pairwise-coprime moduli | hard | 60-90 min |  |
| H036 | Montgomery reduction (REDC) | hard | 60-120 min |  |
| H037 | Bignum addition and subtraction | hard | 60-90 min |  |
| H038 | Bignum schoolbook multiplication | hard | 90-120 min |  |

#### E089 · Common divisors divide linear combinations

`divides_linear_combination` · easy · 2-3 min

- **Spec:** Spec: the topic-wide `ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }` and `lemma DividesLinear(d: int, a: int, b: int, x: int, y: int) requires Divides(d, a) && Divides(d, b) ensures Divides(d, a * x + b * y)`. The learner unpacks both witnesses and supplies the combined witness i * x + j * y.
- **Constructs:** Divides as an exists predicate (the topic-wide definition), two `:|` unpackings, a witness assert with distributivity `assert a * x + b * y == d * (i * x + j * y);`
- **Notes:** Probed: the empty body fails, two :| lines without the assert fail, and with the assert it verifies. It overlaps E42 (EvenTimes: one :| and a product witness). It earns its place as the domain warm-up that introduces Divides and the linear-combination fact. extended_euclid ships it GIVEN, and crt_uniqueness / EuclidPrime use the same move. It replaces the draft's transitivity lemma, a closer copy of E42.

#### E090 · C-style truncated division

`truncated_division` · easy · 2-3 min

- **Spec:** `method CDivMod(a: int, m: int) returns (q: int, r: int) requires m > 0 ensures a == q * m + r ensures -m < r < m ensures a >= 0 ==> r >= 0 ensures a < 0 ==> r <= 0`. This is the remainder rule of C, Java and Rust (truncate toward zero), built from Dafny's Euclidean / and %.
- **Constructs:** Dafny's Euclidean `/` and `%` (0 <= a % m < m even for a < 0) vs truncation, multiple returns
- **Notes:** Probed: the naive body `q, r := a / m, a % m;` fails exactly the sign clause, which is the lesson; adding `if a < 0 && r != 0 { q, r := q + 1, r - m; }` verifies. Guide probes show `-7 % 3 == 2` and `-7 / 3 == -3` as known. Distinct from E22 (repeated subtraction without / or %).

#### E091 · A composite witness

`composite_witness` · easy · 1-2 min

- **Spec:** Spec: the topic-wide `ghost predicate IsPrime(n: int) { n >= 2 && forall d :: 2 <= d < n ==> n % d != 0 }` and `lemma NotPrime91() ensures !IsPrime(91)`. The learner refutes the forall with one concrete divisor.
- **Constructs:** refuting a bounded forall with an instance (`assert 91 % 7 == 0;`), the topic-wide IsPrime predicate
- **Notes:** Probed: the empty body fails and `assert 91 % 7 == 0;` verifies. IsPrime(13), IsPrime(97) and 'even n > 2 is not prime' verify with empty bodies, so they must NOT be spec regions. They work as passing guide probes in contrast to 91. !IsPrime(15) also fails empty, so it is a usable guide experiment.

#### M054 · Fibonacci

`fibonacci` · medium · 5-8 min, was M06

- **Spec:** Existing, with one fix: `ghost function Fib(n: nat): nat { if n < 2 then n else Fib(n - 1) + Fib(n - 2) }` and `method ComputeFib(n: nat) returns (f: nat) ensures f == Fib(n)`, computed iteratively with two running values.
- **Constructs:** two-variable invariant x == Fib(i) && y == Fib(i + 1), simultaneous assignment, for loop
- **Notes:** BUG in the current file: Fib is compiled, so `f := Fib(n);` verifies (re-probed: 2 verified, 0 errors). With `ghost function` the call is rejected, and the intended loop verifies at 5M (probed). Refreeze, and update R10 in the other languages if they share the shortcut. The tier is on the easy edge of medium, kept as the R10 shared problem.

#### M055 · Integer square root

`integer_sqrt` · medium · 5-10 min, was M08

- **Spec:** Existing: `method ISqrt(n: nat) returns (r: nat) ensures r * r <= n < (r + 1) * (r + 1)`, the floor of sqrt(n), using a nonlinear loop guard and invariant. Optional stretch: binary search on [0, n + 1).
- **Constructs:** nonlinear guard `(r + 1) * (r + 1) <= n`, invariant `r * r <= n`, guessed decreases
- **Notes:** There is no spec function to call, so there is no shortcut. Tier honesty: the H3 solution is 3 lines and Z3 handles it. It stays medium as R12, but the guide should push the binary-search stretch so the time estimate is real.

#### M056 · Fast exponentiation

`fast_power` · medium · 15-20 min, was M07

- **Spec:** Existing, with one fix: `ghost function Pow(b: int, e: nat): int { if e == 0 then 1 else b * Pow(b, e - 1) }` and `method FastPow(b: int, e: nat) returns (r: int) ensures r == Pow(b, e)`, by repeated squaring with invariant `r * Pow(x, n) == Pow(b, e)` and a helper lemma `Pow(x * x, k) == Pow(x, 2 * k)`.
- **Constructs:** accumulator invariant, helper lemma by induction, parity case split, nat subtraction trap
- **Notes:** BUG in the current file: Pow is compiled, so `r := Pow(b, e);` verifies (drafter's probe; the same pattern was re-probed on M06). Make Pow ghost and refreeze. The spec cannot force O(log e), since a linear loop also passes; the GOAL says the squaring structure is the exercise.

#### M057 · Sum of cubes

`sum_of_cubes` · medium · 15-20 min, was M43

- **Spec:** Existing: `function SumTo(n: nat): nat`, `function SumCubes(n: nat): nat` and `lemma {:induction false} Nicomachus(n: nat) ensures SumCubes(n) == SumTo(n) * SumTo(n)`, proved by induction with Gauss (2 * SumTo(n) == n * (n + 1)) as a helper and a nonlinear calc.
- **Constructs:** nonlinear induction, calc with lemma hints, a helper lemma (Gauss)
- **Notes:** A lemma-only problem, so the compiled spec functions are harmless (modeling rule exception a). A genuine number-theory identity.

#### M058 · Byte newtype

`byte_newtype` · medium · 8-12 min, was M29

- **Spec:** Existing: `newtype u8 = x: int | 0 <= x < 256`; functions SatAdd, SatSub and Avg with int-level ensures (saturating add/sub, overflow-free average). Fix for SumSat: add `ghost function Sum(s: seq<u8>): int { if |s| == 0 then 0 else Sum(s[..|s| - 1]) + s[|s| - 1] as int }` and change the spec to `method SumSat(s: seq<u8>) returns (t: u8) ensures t as int == if Sum(s) > 255 then 255 else Sum(s)` (the saturating sum).
- **Constructs:** newtype with a range, `as int` / `as u8` conversions, range checks as verification errors (no wrap-around), a saturation invariant over a prefix sum
- **Notes:** BUG in the current file: SumSat's ensures (every s[i] <= t) is met by `t := 255;` (probed: verifies). With the Sum spec, `t := 255` fails, and a loop `t := SatAdd(t, s[i])` with invariant `t as int == min(255, Sum(s[..i]))`, plus `Sum(s[..i]) >= 0` and `s[..i+1][..i] == s[..i]`, verifies at 5M (probed). Refreeze. The int-backed newtype avoids the bv/int bridge trap.

#### M059 · Bit tricks

`bit_tricks` · medium · 8-12 min, was M30

- **Spec:** Existing: IsPowerOfTwo(x: bv8) with `r <==> x in {1, 2, ..., 128}`; LowestSetBit(x: bv8), pinned down as the single set bit that is the lowest, with all bits below it clear; and `ClearLowestSetBit(x) == x ^ LowestSetBit(x)`. All are proved by bit-blasting. Add the card line `BANNED: LowestSetBit` so ClearLowestSetBit cannot copy its own spec.
- **Constructs:** bv8, & | ^ ! << >>, two's-complement negation `x & -x`, `x & (x - 1)`
- **Notes:** Probed: the current ClearLowestSetBit is solved by its own ensures text `x ^ LowestSetBit(x)`. banned_hits uses word boundaries, so banning LowestSetBit does not hit ClearLowestSetBit or the spec regions. It is pure bv reasoning; never add int-level ensures (bv8 -> int lemmas run out of resource, probed).

#### M060 · Euclidean division is unique (mod toolkit)

`division_is_unique` · medium · 15-20 min

- **Spec:** Three spec lemmas: `DivModUnique(x: int, m: int, q: int, r: int) requires m > 0 && 0 <= r < m && x == q * m + r ensures x / m == q && x % m == r`; `ModAddMul(a: int, k: int, m: int) requires m > 0 ensures (a + k * m) % m == a % m`; `ModMul(a: int, b: int, m: int) requires m > 0 ensures (a * b) % m == ((a % m) * (b % m)) % m`. These are the facts the (unavailable) Std library would provide, proved by hand.
- **Constructs:** case split on the quotient difference, a monotonicity helper `d * m >= m`, calling DivModUnique with chosen q and r, a decomposition assert
- **Notes:** Probed by the drafter: all three run out of resource with empty bodies at 10M. With MulMono plus a case split on q - x/m, DivModUnique verifies; ModAddMul is one call; ModMul is a decomposition plus ModAddMul. Trap: Z3 knows x == (x/m)*m + x%m but not uniqueness, and even Divides(d, n) ==> n % d == 0 runs out of resource without DivModUnique (re-probed). Later problems ship these three as GIVEN.

#### M061 · GCD by Euclid

`gcd_euclid` · medium · 15-20 min, was M09

- **Spec:** Existing: `ghost predicate Divides` and `method Gcd(a: nat, b: nat) returns (g: nat) ensures Divides(g, a) && Divides(g, b) ensures forall d :: Divides(d, a) && Divides(d, b) ==> Divides(d, g)`, by the loop x, y := y, x % y. The invariant is that the set of common divisors never changes.
- **Constructs:** invariant quantified over all divisors, a % step lemma, forall statement calling the lemma, witness repacking
- **Notes:** Divides is already ghost, so there is no shortcut. Its Divides text is the topic-wide one; keep it identical in the new problems.

#### M062 · Extended Euclid (Bezout coefficients)

`extended_euclid` · medium · 15-20 min

- **Spec:** `method ExtGcd(a: nat, b: nat) returns (g: nat, x: int, y: int) requires a > 0 || b > 0 ensures g > 0 && Divides(g, a) && Divides(g, b) ensures a * x + b * y == g ensures forall d :: Divides(d, a) && Divides(d, b) ==> Divides(d, g) decreases b`, recursive. The last ensures (g is the greatest common divisor) follows from the Bezout identity. GIVEN: DividesLinear (proved in divides_linear_combination).
- **Constructs:** recursive method with multiple returns and a frozen `decreases b`, the coefficient update (y', x' - (a / b) * y') proved in its own lemma or calc, Divides witness repacking through a = b * q + a % b, lifting DividesLinear with a forall statement
- **Notes:** Probed by the drafter: the first two ensures verify at 5M. Re-probed: without `decreases b`, Dafny's default (a, b) fails termination for the call on (b, a % b), so `decreases b` is frozen in the spec region. The re-probed lemma form shows the update step must sit in its own small lemma (BezoutStep) or the proof runs out of resource. It differs from M09: certificates and coefficients, not a divisor-set loop invariant.

#### M063 · Modular inverse

`modular_inverse` · medium · 15-20 min

- **Spec:** Spec: `datatype Option<T> = None | Some(value: T)` and `method ModInverse(a: nat, m: nat) returns (r: Option<nat>) requires m >= 2 ensures r.Some? ==> r.value < m && (a * r.value) % m == 1 ensures r.None? ==> forall x: int :: (a * x) % m != 1`. GIVEN: ExtGcd (proved in extended_euclid) and the mod toolkit.
- **Constructs:** calling a specified method (ExtGcd), an Option result, the 'None implies no inverse exists' forall, a 'g >= 2 divides a and m, so it divides 1' contradiction lemma, normalizing x % m
- **Notes:** Probed by the drafter: verifies at 5M once split into lemmas NoInverse and InverseCase (two ModAddMul calls); the monolithic version runs out of resource, so the SKELETON says 'one lemma per case'. a == 0 returns None and is proved automatically.

#### M064 · Chinese remainder: construct the solution

`crt_two_moduli` · medium · 10-15 min

- **Spec:** `method Crt2(a: int, b: int, m: int, n: int, u: int, v: int) returns (x: int) requires m > 0 && n > 0 && m * u + n * v == 1 ensures 0 <= x < m * n && x % m == a % m && x % n == b % n`. Coprimality is given as a Bezout certificate (u, v). GIVEN: the mod toolkit.
- **Constructs:** the CRT combination formula x = (a*n*v + b*m*u) % (m*n), rewriting with the certificate (n*v == 1 - m*u), ModAddMul with chosen multipliers, regrouping asserts
- **Notes:** Re-probed: the formula alone runs out of resource, so it is not automatic. The drafter's 4 ModAddMul calls plus 4 regrouping asserts verify at 5M. Trap: Z3 does not see x % m == t % m for x = t % (m*n); the learner writes t == x + (k*n)*m.

#### M065 · Euclid's lemma and CRT uniqueness

`crt_uniqueness` · medium · 15-20 min

- **Spec:** Two spec lemmas: `EuclidLemma(m: int, n: int, u: int, v: int, k: int) requires m * u + n * v == 1 && Divides(m, n * k) ensures Divides(m, k)`, and `CrtUnique(m: int, n: int, u: int, v: int, x: int, y: int) requires m > 0 && n > 0 && m * u + n * v == 1 && 0 <= x < m * n && 0 <= y < m * n && x % m == y % m && x % n == y % n ensures x == y`. GIVEN: the mod toolkit.
- **Constructs:** the Bezout trick k == k*(m*u + n*v), equal residues give Divides(m, x - y), 'a multiple of p strictly between -p and p is 0' lemma, an explicit associativity hint
- **Notes:** Probed by the drafter: verifies at 5M with helpers SameResidue and SmallMultiple, after the hint `assert m * (n * l) == (m * n) * l`. Re-probed: the empty and half-done EuclidLemma both fail. Its EuclidLemma is GIVEN in prime_factorization_unique and montgomery_reduction.

#### M066 · Trial division up to sqrt(n)

`trial_division` · medium · 15-20 min

- **Spec:** Two spec regions: `lemma SqrtCutoff(n: int) requires n >= 2 && forall d :: 2 <= d && d * d <= n ==> n % d != 0 ensures IsPrime(n)` (IsPrime ghost, the topic-wide text), and `method IsPrimeTD(n: nat) returns (b: bool) ensures b <==> IsPrime(n)`. The lemma is the mathematical content: a divisor k with k*k > n has a cofactor n / k with (n/k)^2 <= n. GIVEN: the mod toolkit.
- **Constructs:** cofactor argument (n == j*k, j < k, j*j <= n), a monotone-product helper lemma, forall statement with a contradiction, a loop with the nonlinear guard `d * d <= n`, bridging 'no divisor below d and d*d > n' to the d-free premise
- **Notes:** Re-probed in this d-free form: the empty SqrtCutoff fails, and the cofactor proof (Mono helper, DivModUnique(n, j, k, 0)) plus the method verify at 5M. The d-free form replaces the draft's (n, d) form so the sieve can use it GIVEN as is. The spec cannot force the cutoff in the method (a loop to n also passes), so the cutoff theorem is its own frozen lemma. IsPrime MUST be ghost: probed, `b := IsPrime(n)` verifies when it is compiled.

#### M067 · Short division of a bignum

`bignum_short_division` · medium · 15-20 min

- **Spec:** Big-endian `ghost function Val(s: seq<nat>, B: nat): nat { if |s| == 0 then 0 else Val(s[..|s|-1], B) * B + s[|s|-1] }`. `method ShortDiv(a: seq<nat>, B: nat, d: nat) returns (q: seq<nat>, r: nat) requires B >= 2 && 1 <= d <= B && forall i :: 0 <= i < |a| ==> a[i] < B ensures |q| == |a| && forall i :: 0 <= i < |q| ==> q[i] < B ensures r < d && Val(q, B) * d + r == Val(a, B)`. This is schoolbook division by a one-digit divisor, most significant digit first.
- **Constructs:** for loop with a value invariant `Val(q, B) * d + r == Val(a[..i], B)`, seq extensionality `a[..i+1][..i] == a[..i]`, nonlinear helper lemmas (t < d*B implies t/d < B; the step calc)
- **Notes:** Probed by the drafter: verifies at 5M with lemmas Fits, DivBound and Step; the monolithic version runs out of resource. Val is ghost, so exec code cannot convert to int. The GOAL states that this problem is big-endian (Val), unlike the little-endian Value of the hards.

#### H032 · Prime factorization by trial division

`prime_factorization` · hard · 45-90 min

- **Spec:** Spec: the topic-wide `function Product(s: seq<nat>): nat` (peel last), ghost IsPrime, and `method Factor(n: nat) returns (fs: seq<nat>) requires n >= 1 ensures Product(fs) == n ensures forall i :: 0 <= i < |fs| ==> IsPrime(fs[i]) ensures forall i, j :: 0 <= i < j < |fs| ==> fs[i] <= fs[j]`. This is existence of a sorted prime factorization; uniqueness is the next hard. GIVEN: the mod toolkit.
- **Constructs:** loop with lexicographic `decreases m, m - d`, invariants Product(fs) * m == n and 'm has no divisor in [2, d)', 'the smallest divisor is prime' lemma, divisor transfer through a quotient, a seq-append product lemma
- **Milestones:**
  1. lemma SmallestIsPrime(m: int, d: int) requires d >= 2 && m > 0 && m % d == 0 && forall k :: 2 <= k < d ==> m % k != 0 ensures IsPrime(d)
  2. lemma QuotientKeeps(m: int, d: int, e: int) requires d >= 2 && m > 0 && m % d == 0 && e >= 2 && (m / d) % e == 0 ensures m % e == 0
  3. lemma ProductStep(fs: seq<nat>, d: nat, q: nat, n: nat) requires Product(fs) * (q * d) == n ensures Product(fs + [d]) * q == n
  4. lemma Shrink(q: nat, d: nat) requires d >= 2 && q * d > 1 ensures q < q * d
- **Notes:** Solution path: m, d := n, 2; while m > 1: if m % d == 0 then push d and set m := m / d, else d := d + 1; invariants: product, all primes, all <= d, sorted, no divisor of m below d. Probed end to end by the drafter: verifies at 5M with the four milestones plus a ModTrans helper. Traps: termination needs Shrink and `assert d < m` in the else branch; an inline `q * d >= q * 2` runs out of resource.

#### H033 · Uniqueness of prime factorization

`prime_factorization_unique` · hard · 60-120 min

- **Spec:** Spec: the topic-wide Divides, IsPrime and Product, and `lemma {:induction false} FactorizationUnique(fs: seq<nat>, gs: seq<nat>) requires (forall i :: 0 <= i < |fs| ==> IsPrime(fs[i])) && (forall i :: 0 <= i < |gs| ==> IsPrime(gs[i])) requires (forall i, j :: 0 <= i < j < |fs| ==> fs[i] <= fs[j]) && (forall i, j :: 0 <= i < j < |gs| ==> gs[i] <= gs[j]) requires Product(fs) == Product(gs) ensures fs == gs`: two sorted prime factorizations of the same number are identical. GIVEN: DivModUnique (the mod toolkit), EuclidLemma (proved in crt_uniqueness) and `lemma BezoutExists(a: nat, b: nat) requires a > 0 || b > 0 ensures exists g: nat, x: int, y: int :: g > 0 && Divides(g, a) && Divides(g, b) && a * x + b * y == g` (author-proved lemma form of extended_euclid, since lemmas cannot call methods).
- **Constructs:** Euclid's lemma for primes from a Bezout certificate (gcd(p, |a|) is 1 or p), lemma with an out-parameter (`lemma ... returns (j: nat)`) as a constructive witness, induction peeling the largest factor, sortedness to compare last elements, cancellation of a positive factor, mutual lemmas with lexicographic decreases
- **Milestones:**
  1. lemma EuclidPrime(p: int, a: int, b: int) requires IsPrime(p) && Divides(p, a * b) ensures Divides(p, a) || Divides(p, b)
  2. lemma PrimeDividesPrime(p: nat, x: nat) requires IsPrime(p) && IsPrime(x) && Divides(p, x) ensures p == x
  3. lemma PrimeInProduct(p: nat, s: seq<nat>) returns (j: nat) requires IsPrime(p) && (forall i :: 0 <= i < |s| ==> IsPrime(s[i])) && Divides(p, Product(s)) ensures j < |s| && s[j] == p
  4. lemma ProductGe2(s: seq<nat>) requires |s| > 0 && all prime ensures Product(s) >= 2, and lemma Cancel(a: int, b: int, p: int) requires p > 0 && a * p == b * p ensures a == b
- **Notes:** Solution path: induction on |fs|. Empty cases use ProductGe2. Otherwise p = last(fs) divides Product(gs), so PrimeInProduct puts p in gs and p <= last(gs) by sortedness; symmetrically last(gs) <= p. So they are equal: Cancel, recurse on the prefixes, and `assert fs == fs[..|fs|-1] + [p]`. Probed end to end (r13_ftauniq.dfy): 20 verified at 5M, including EuclidPrime from BezoutExists and EuclidLemma, and BezoutExists itself (it needs its update step in a separate BezoutStep lemma). Replaces the draft's fibonacci_doubling, which duplicated topic 01 H006. It pairs with prime_factorization (existence vs uniqueness), and its Euclid's lemma is the prime form, not crt_uniqueness's certificate form.

#### H034 · Sieve of Eratosthenes

`sieve_of_eratosthenes` · hard · 60-90 min

- **Spec:** Frozen functional sieve (compiled, in the spec region): `function Cross(marks: seq<bool>, p: nat, j: nat): (r: seq<bool>) requires p >= 1 ensures |r| == |marks| decreases |marks| - j { if j >= |marks| then marks else Cross(marks[j := false], p, j + p) }`; `function SieveFrom(marks: seq<bool>, p: nat): (r: seq<bool>) requires p >= 2 ensures |r| == |marks| decreases |marks| - p { if p * p >= |marks| then marks else SieveFrom(if marks[p] then Cross(marks, p, p * p) else marks, p + 1) }`; `function Sieve(n: nat): (r: seq<bool>) ensures |r| == n + 1 { SieveFrom(seq(n + 1, k => k >= 2), 2) }`. Spec: `lemma {:induction false} SieveCorrect(n: nat) ensures forall k :: 0 <= k <= n ==> (Sieve(n)[k] <==> IsPrime(k))` (IsPrime ghost). GIVEN: the mod toolkit and SqrtCutoff (proved in trial_division).
- **Constructs:** frozen-algorithm correctness, generalizing a recursion into an invariant predicate, a characterization lemma for Cross by induction on |marks| - j, 'a non-prime p adds nothing' via its smaller factor, the sqrt-cutoff argument at exit
- **Milestones:**
  1. lemma {:induction false} CrossSpec(marks: seq<bool>, p: nat, j: nat, k: nat) requires p >= 1 && k < |marks| ensures Cross(marks, p, j)[k] == (marks[k] && !(k >= j && (k - j) % p == 0)) decreases |marks| - j
  2. ghost predicate Inv(marks: seq<bool>, p: nat) { forall k :: 0 <= k < |marks| ==> (marks[k] <==> k >= 2 && forall d :: 2 <= d < p && d * d <= k ==> k % d != 0) } (the initial mask satisfies Inv(_, 2) automatically)
  3. lemma StepInv(marks: seq<bool>, p: nat) requires p >= 2 && p * p < |marks| && Inv(marks, p) ensures Inv(if marks[p] then Cross(marks, p, p * p) else marks, p + 1)
  4. lemma {:induction false} FromInv(marks: seq<bool>, p: nat) requires p >= 2 && Inv(marks, p) ensures forall k :: 0 <= k < |marks| ==> (SieveFrom(marks, p)[k] <==> IsPrime(k)) decreases |marks| - p
- **Notes:** Solution path (probed end to end, r9_sieve_full.dfy, 16 verified at 5M): CrossSpec by induction with one ModAddMul; StepInv case marks[p] true via CrossSpec plus ModAddMul(k - p*p, p, p), case false via `var d' :| 2 <= d' < p && d' * d' <= p && p % d' == 0;` and a ModTrans helper; FromInv by induction following SieveFrom, and at exit every d with d*d <= k is < p (a MulMono helper), then SqrtCutoff; SieveCorrect is one FromInv call. About 50 proof lines. The algorithm is frozen because an open-implementation sieve could call per-k trial division. No trigger warnings.

#### H035 · Chinese remainder for k pairwise-coprime moduli

`crt_many_moduli` · hard · 60-90 min

- **Spec:** Spec: `function Prod(ms: seq<int>): int { if |ms| == 0 then 1 else Prod(ms[..|ms| - 1]) * ms[|ms| - 1] }`, `ghost predicate Coprime(a: int, b: int) { exists u, v :: a * u + b * v == 1 }`, and `method CrtAll(rs: seq<int>, ms: seq<int>) returns (x: int) requires |rs| == |ms| && (forall i :: 0 <= i < |ms| ==> ms[i] >= 2) requires forall i, j :: 0 <= i < j < |ms| ==> Coprime(ms[i], ms[j]) ensures 0 <= x < Prod(ms) && forall i :: 0 <= i < |ms| ==> x % ms[i] == rs[i] % ms[i]`. GIVEN: the mod toolkit, ExtGcd (proved in extended_euclid) and Crt2 (proved in crt_two_moduli).
- **Constructs:** fold over moduli with invariant 'x solves the prefix modulo M == Prod(ms[..i])', obtaining a Bezout certificate for (M, ms[i]) from ExtGcd (g == 1 because g | 1), coprimality of a product by induction, transferring residues from M to a factor of M
- **Milestones:**
  1. lemma CoprimeProduct(a: int, b: int, c: int) requires Coprime(a, c) && Coprime(b, c) ensures Coprime(a * b, c), then lemma PrefixCoprime(ms: seq<int>, i: nat) requires i < |ms| && pairwise coprime ensures Coprime(Prod(ms[..i]), ms[i]) by induction on i
  2. lemma GcdIsOne(a: int, b: int, g: int) requires g > 0 && Divides(g, a) && Divides(g, b) && Coprime(a, b) ensures g == 1
  3. lemma ResidueTransfer(x: int, y: int, M: int, m: int) requires M > 0 && m > 0 && Divides(m, M) && x % M == y % M ensures x % m == y % m
  4. lemma FactorOfPrefix(ms: seq<int>, i: nat, j: nat) requires j < i <= |ms| ensures Divides(ms[j], Prod(ms[..i]))
- **Notes:** Solution path (the fold is probed with milestones assumed, r10_crt.dfy, verifies at 5M): x, M := 0, 1; for i: PrefixCoprime; g, u, v := ExtGcd(M as nat, ms[i] as nat); GcdIsOne; x' := Crt2(x, rs[i], M, ms[i], u, v); old residues survive by FactorOfPrefix and ResidueTransfer(x', x, M, ms[j]); M := M * ms[i]. It needs `assert ms[..i+1][..i] == ms[..i]` and `assert ms[..|ms|] == ms`. CoprimeProduct with `var u, v :| ...` was probed by the drafter. Prod is frozen in prefix form, because the loop extends prefixes. It replaces the brief's base-conversion idea.

#### H036 · Montgomery reduction (REDC)

`montgomery_reduction` · hard · 60-120 min

- **Spec:** Named subset: REDC from Montgomery (1985), with one conditional final subtraction. R is any integer > 0; in hardware R = 2^k, so division by R is a shift. Spec regions: `method Redc(T: int, N: int, R: int, Np: int) returns (t: int) requires N > 0 && R > 0 && 0 <= T < N * R && (N * Np) % R == R - 1 ensures 0 <= t < N && (t * R) % N == T % N`; `method MontMul(a: int, b: int, N: int, R: int, Np: int) returns (c: int) requires 0 < N < R && 0 <= a < N && 0 <= b < N && (N * Np) % R == R - 1 ensures 0 <= c < N && (c * R) % N == (a * b) % N`; `lemma RCancel(x: int, y: int, N: int, R: int, Np: int) requires N > 0 && R > 0 && (N * Np) % R == R - 1 && 0 <= x < N && 0 <= y < N && (x * R) % N == (y * R) % N ensures x == y` (the Montgomery representation x -> x*R mod N is faithful). GIVEN: the mod toolkit and EuclidLemma (proved in crt_uniqueness).
- **Constructs:** the REDC algorithm m := ((T % R) * Np) % R; t := (T + m * N) / R; conditional subtraction; divisibility of T + m*N by R; bounding t < 2N; congruence mod N; extracting the certificate N*(-Np) + R*((N*Np)/R + 1) == 1 for Euclid's lemma
- **Milestones:**
  1. lemma RedcDivisible(T: int, N: int, R: int, Np: int) requires R > 0 && (N * Np) % R == R - 1 ensures (T + (((T % R) * Np) % R) * N) % R == 0
  2. lemma RedcBound(T: int, N: int, R: int, m: int, t: int) requires N > 0 && R > 0 && 0 <= T < N * R && 0 <= m < R && T + m * N == t * R ensures 0 <= t < 2 * N
  3. lemma ShiftCong(t: int, R: int, N: int) requires N > 0 ensures ((t - N) * R) % N == (t * R) % N
  4. lemma Certificate(N: int, R: int, Np: int) requires R > 0 && (N * Np) % R == R - 1 ensures N * (-Np) + R * ((N * Np) / R + 1) == 1 (then RCancel: N divides R*(x - y), EuclidLemma, and |x - y| < N forces 0)
- **Notes:** Probed: RedcDivisible, RedcBound, ShiftCong and Redc (drafter); RCancel re-probed (empty: out of resource; the proof with GIVEN EuclidLemma, the quotient decomposition and a Mono helper verifies at 5M). MontMul is one Redc call on a*b, with a*b < N*N <= N*R as a small nonlinear lemma. A monolithic Redc runs out of resource, so the SKELETON splits the work. This is the algorithm inside RSA/ECC modular multipliers. The guide's test instance is N = 13, R = 16, Np = 11 (13*11 = 143 ≡ 15 mod 16).

#### H037 · Bignum addition and subtraction

`bignum_add_subtract` · hard · 60-90 min

- **Spec:** Little-endian ghost `Value(s, B)`, ghost `Digits(s, B)` and `function Pow(b: nat, e: nat): nat` (topic-wide text). Spec regions: `method Add(a: seq<nat>, b: seq<nat>, B: nat) returns (r: seq<nat>) requires B >= 2 && Digits(a, B) && Digits(b, B) ensures |r| == (if |a| >= |b| then |a| else |b|) + 1 && Digits(r, B) && Value(r, B) == Value(a, B) + Value(b, B)` and `method Sub(a: seq<nat>, b: seq<nat>, B: nat) returns (r: seq<nat>) requires B >= 2 && Digits(a, B) && Digits(b, B) && |b| <= |a| && Value(b, B) <= Value(a, B) ensures |r| == |a| && Digits(r, B) && Value(r, B) + Value(b, B) == Value(a, B)`.
- **Constructs:** carry invariant `Value(r) + carry * Pow(B, i) == Value(a[..min(i, |a|)]) + Value(b[..min(i, |b|)])` (missing digits read as 0), borrow invariant, a prefix-extension lemma, a value bound showing the final borrow is 0, seq extensionality, variables-only carry algebra lemmas
- **Milestones:**
  1. lemma {:induction false} ValuePrefix(s: seq<nat>, B: nat, i: nat) requires i < |s| ensures Value(s[..i+1], B) == Value(s[..i], B) + s[i] * Pow(B, i)
  2. lemma {:induction false} ValueBound(s: seq<nat>, B: nat) requires B >= 2 && Digits(s, B) ensures Value(s, B) < Pow(B, |s|)
  3. lemma Push(r: seq<nat>, B: nat, d: nat) ensures Value(r + [d], B) == Value(r, B) + d * Pow(B, |r|), and the variables-only lemma Split(t: int, B: int, P: int) requires B >= 2 && t >= 0 ensures (t % B) * P + (t / B) * (B * P) == t * P
  4. lemma BorrowZero: if Value(r) - borrow * Pow(B, |a|) == Value(a) - Value(b) >= 0 with Digits(r) and |r| == |a|, then borrow == 0 (via ValueBound)
- **Notes:** Solution path: one for loop to max(|a|, |b|) with carry in {0, 1}, then append the carry. Sub is a loop to |a| with borrow in {0, 1}, then BorrowZero. Probed: ValuePrefix and ValueBound (drafter); the Add loop re-probed (r11_add.dfy), which runs out of resource when monolithic and verifies at 5M with Ext/Push/Split/AddStep/DigitBound and `assert Pow(B, i + 1) == B * Pow(B, i)`. Sub is not probed but mirrors Add. Value is ghost, so there is no int shortcut. A compiled-evaluation detour needs a fixed-length digit conversion plus ValueBound, which is no easier.

#### H038 · Bignum schoolbook multiplication

`bignum_multiply` · hard · 90-120 min

- **Spec:** Little-endian ghost `Value(s, B)`, ghost `Digits(s, B)` and `Pow`. `method Mul(a: seq<nat>, b: seq<nat>, B: nat) returns (r: seq<nat>) requires B >= 2 && Digits(a, B) && Digits(b, B) ensures |r| == |a| + |b| && Digits(r, B) && Value(r, B) == Value(a, B) * Value(b, B)`. Schoolbook: accumulate the partial products a[i]*b[j] into column i + j with deferred carries, then one carry-normalization pass. GIVEN: ValuePrefix and ValueBound (proved in bignum_add_subtract).
- **Constructs:** unnormalized digit vector (entries may exceed B), a seq-update value lemma, nested loop invariant over (i, j), carry normalization with an unbounded carry, Pow(B, x + y) == Pow(B, x) * Pow(B, y), showing the final carry is 0 from a value bound
- **Milestones:**
  1. lemma {:induction false} ValueUpdate(s: seq<nat>, B: nat, k: nat, x: nat) requires k < |s| ensures Value(s[k := s[k] + x], B) == Value(s, B) + x * Pow(B, k)
  2. lemma ValueZeros(n: nat, B: nat) ensures Value(seq(n, _ => 0), B) == 0, and lemma PowAdd(B: nat, x: nat, y: nat) ensures Pow(B, x + y) == Pow(B, x) * Pow(B, y)
  3. the inner-loop invariant: Value(c, B) == Value(a[..i], B) * Value(b, B) + a[i] * Pow(B, i) * Value(b[..j], B) (uses ValuePrefix on a and b)
  4. method Normalize(c: seq<nat>, B: nat) returns (r: seq<nat>, carry: nat) requires B >= 2 ensures |r| == |c| && Digits(r, B) && Value(r, B) + carry * Pow(B, |c|) == Value(c, B); then carry == 0 because Value(c, B) < Pow(B, |a|) * Pow(B, |b|) (ValueBound, PowAdd)
- **Notes:** Solution path: c := seq(|a| + |b|, _ => 0); for i, for j: c := c[i + j := c[i + j] + a[i] * b[j]] (ValueUpdate keeps the invariant); then Normalize, with final carry 0 by ValueBound(a), ValueBound(b) and PowAdd. Probed: ValueUpdate and ValueBound (drafter); the loops and Normalize are not probed, but Normalize is the Add loop shape (re-probed) with an unbounded carry. ValuePrefix/ValueBound ship GIVEN to keep it within 2 h. The deferred-carry structure is what separates it from the add/subtract hard.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Std library (Std.Arithmetic.DivMod) under the checker's flags | **no** | Re-probed (r1_std.dfy): `import opened Std.Arithmetic.DivMod` -> "Error: module Std does not exist (position 0 in path Std.Arithmetic.DivMod)". tools/check.py line 458: cmd = [dafny, "verify", "--resource-limit", N, "--cores", "2", file], with no --standard-libraries |
| Divides linear combination (easy warm-up is not automatic, and its assert is necessary) | yes | Re-probed (r6_probes.dfy): `lemma LinA(d,a,b,x,y) requires Divides(d,a) && Divides(d,b) ensures Divides(d, a*x + b*y) { var i :\| a == d*i; var j :\| b == d*j; }` -> postcondition error. Adding `assert a * x + b * y == d * (i * x + j * y);` (LinB) verifies. The draft's transitivity lemma behaves the same (r5_trans.dfy: fails without the regrouping assert), but it copies E42 more closely |
| Divides -> % direction is not automatic even with the witness | yes | r2_divmod.dfy / r5_trans.dfy: `requires d > 0 && Divides(d, n) ensures n % d == 0` gives "Verification out of resource" with an empty body, with `var k :\| n == d * k;`, and with `assert n == k * d + 0;`. The direction `n % d == 0 ==> Divides(d, n)` verifies with `assert n == d * (n / d);`. So every Divides -> % step needs the GIVEN DivModUnique |
| Euclidean / and % on negatives; the truncated-division warm-up | yes | r6_probes.dfy: CDivMod with body `q, r := a / m, a % m;` -> postcondition error. Adding `if a < 0 && r != 0 { q, r := q + 1, r - m; }` verifies |
| IsPrime automation boundary (composite-witness warm-up) | yes | r6_probes.dfy: `ensures !IsPrime(91) {}` fails; `{ assert 91 % 7 == 0; }` verifies; `ensures !IsPrime(15) {}` also fails; `ensures IsPrime(97) {}` verifies automatically (so positive concrete primality must never be a spec region) |
| Nonlinear mod facts are not automatic (the toolkit medium is honest) | yes | Drafter's probe (toolkit.dfy): empty DivModUnique, ModAddMul and ModMul are each "Verification out of resource" at 10M. They are proved with MulMono plus a case split, one DivModUnique call, and a decomposition |
| bv8 <-> int bridge | **no** | Re-probed (r3_bv.dfy): `lemma WrapAdd(x: bv8, y: bv8) ensures (x + y) as int == (x as int + y as int) % 256 {}` -> "Verification out of resource (WrapAdd)" at 10M |
| Compiled spec functions let exec code skip the work (existing M06/M07 bug), and the ghost fix | **no** | Re-probed (r4_fib.dfy): M06 with `function Fib` and body `f := Fib(n);` -> "2 verified, 0 errors". With `ghost function Fib` (r17_m06.dfy): "a call to a ghost function is allowed only in specification contexts". The intended loop with `invariant x == Fib(i) && y == Fib(i + 1)` verifies at 5M (r18_m06ok.dfy) |
| Existing M29 SumSat spec admits a constant | **no** | r15_m29.dfy: `method SumSat(s: seq<u8>) returns (t: u8) ensures forall i :: 0 <= i < \|s\| ==> s[i] <= t { t := 255; }` verifies. With `ghost function Sum(s: seq<u8>): int` (prefix recursion) and `ensures t as int == if Sum(s) > 255 then 255 else Sum(s)`, `t := 255` fails and a SatAdd loop verifies at 5M |
| Existing M30 ClearLowestSetBit spec is met by copying it | **no** | r16_m30.dfy: `function ClearLowestSetBit(x: bv8): bv8 ensures ClearLowestSetBit(x) == x ^ LowestSetBit(x) { x ^ LowestSetBit(x) }` verifies (as does the intended `x & (x - 1)`). tools/check.py banned_hits uses word boundaries for word names, so `BANNED: LowestSetBit` does not hit ClearLowestSetBit |
| Extended Euclid needs an explicit decreases | yes | r7_ext.dfy: `method E(a: nat, b: nat) returns (g: nat) requires a > 0 \|\| b > 0 { if b == 0 { g := a; } else { g := E(b, a % b); } }` -> "cannot prove termination; try supplying a decreases clause". The drafter's ExtGcd with `decreases b` verifies at 5M (p9_extgcd.dfy) |
| Bezout as a lemma (lemma form of ExtGcd, for the GIVEN BezoutExists) | yes | r13_ftauniq.dfy: `lemma {:induction false} BezoutExists(a: nat, b: nat) requires a > 0 \|\| b > 0 ensures exists g: nat, x: int, y: int :: g > 0 && Divides(g, a) && Divides(g, b) && a * x + b * y == g decreases b`, using a recursive call and `var g: nat, x: int, y: int :\| ...`, runs out of resource when monolithic and verifies at 5M once the update is a separate BezoutStep lemma |
| CRT combination formula is not automatic | yes | r6_probes.dfy: Crt2 with only `x := (a * n * v + b * m * u) % (m * n);` -> "Verification out of resource (Crt2)". The drafter's solution with 4 ModAddMul calls verifies at 5M (p11_mid.dfy) |
| Euclid's lemma from a certificate is not automatic | yes | r6_probes.dfy: EuclidLemma with an empty body, and with only `var j :\| n * k == m * j; assert k == k * (m * u + n * v);`, both give postcondition errors. The drafter's full proof verifies at 5M (p14_uniq.dfy) |
| Trial division with a d-free SqrtCutoff lemma | yes | r12_td.dfy: `lemma SqrtCutoff(n: int) requires n >= 2 && forall d :: 2 <= d && d * d <= n ==> n % d != 0 ensures IsPrime(n) {}` -> postcondition error. The cofactor proof (j := n / k, Mono helper, GIVEN DivModUnique(n, j, k, 0)) and method IsPrimeTD (`while d * d <= n`, then a forall statement bridging to the d-free premise) verify at 5M |
| Sieve of Eratosthenes correctness end to end (frozen functional sieve) | yes | r9_sieve_full.dfy: frozen Cross/SieveFrom/Sieve (well-formed); the empty SieveCorrect fails; CrossSpec (induction on \|marks\| - j with one ModAddMul), Inv, StepInv (case marks[p] false: `var d' :\| 2 <= d' < p && d' * d' <= p && p % d' == 0;` plus ModTrans) and FromInv (exit via SqrtCutoff), with SieveCorrect := FromInv(seq(n + 1, k => k >= 2), 2), give "16 verified, 0 errors" at 5M (GIVEN lemmas bodyless in the probe); no trigger warnings |
| k-moduli CRT fold | yes | r10_crt.dfy: CrtAll with `for i := 0 to \|ms\|`, invariants M == Prod(ms[..i]) && M >= 1, 0 <= x < M, and prefix residues, calling GIVEN ExtGcd(M as nat, ms[i] as nat) and Crt2 plus the milestones PrefixCoprime/GcdIsOne/ResidueTransfer/FactorOfPrefix (bodyless), verifies at 5M ("7 verified, 0 errors"). It needs `assert ms[..i+1][..i] == ms[..i];` and `assert ms[..\|ms\|] == ms;` |
| Bignum Add loop (little-endian Value, carry) | yes | r11_add.dfy: a monolithic loop -> "Verification out of resource (Add)". With lemmas Ext (padded prefix), Push (Value(r + [d]) == Value(r) + d * Pow(B, \|r\|)), Split/AddStep (variables-only carry algebra) and DigitBound, plus `assert Pow(B, i + 1) == B * Pow(B, i);`, it verifies at 5M ("15 verified, 0 errors", ValuePrefix bodyless) |
| Little-endian bignum lemmas (ValuePrefix, ValueUpdate, ValueBound) | yes | Drafter's probe (p16_big.dfy, p22_big.dfy): all three are proved {:induction false} at 5M |
| Bignum short division (big-endian Val) | yes | Drafter's probe (p17_sdiv.dfy): ShortDiv verifies at 5M with lemmas Fits, DivBound and Step; the monolithic version runs out of resource |
| Uniqueness of prime factorization (lemma with out-parameter, peel-last induction) | yes | r13_ftauniq.dfy: FactorizationUnique (induction on \|fs\|, last elements equal by sortedness, Cancel), PrimeInProduct as `lemma ... returns (j: nat)`, PrimeDividesPrime, ProductGe2/ProductPos (mutual, `decreases \|s\|, 1` / `\|s\|, 2`), and EuclidPrime from BezoutExists + EuclidLemma: "20 verified, 0 errors" at 5M (DivModUnique and EuclidLemma bodyless in the probe) |
| Montgomery RCancel from the REDC certificate | yes | r14_rcancel.dfy: the empty RCancel -> "Verification out of resource". The proof (c := (N*Np)/R; assert N*(-Np) + R*(c+1) == 1; quotient decomposition; GIVEN EuclidLemma; a Mono helper to show k == 0) verifies at 5M. The drafter's RedcDivisible, RedcBound, ShiftCong and Redc verify at 5M (p15_redc.dfy) |
| Prime factorization existence by trial division | yes | Drafter's probe (p23_factor.dfy): Factor verifies at 5M with SmallestIsPrime, QuotientKeeps, ProductStep, Shrink and ModTrans |
| Cross-topic duplicate: fast-doubling Fibonacci | **no** | plan/catalog/dafny/01_specs_lemmas_proof_engineering.md line 232: H006 'Fast-doubling Fibonacci: isolating nonlinear steps' (FibAdd, Doubling, frozen n/2 recursion) is the draft's fibonacci_doubling. That entry was dropped here |

**Open questions for the topic pilot:**

- Cross-topic duplicate: the topic 01 catalog (plan/catalog/dafny/01_specs_lemmas_proof_engineering.md, H006) already has fast-doubling Fibonacci with FibAdd, Doubling and a frozen n/2 recursion, so this review dropped the draft's fibonacci_doubling and added prime_factorization_unique. If topic 01 drops its H006 instead (its domain is number theory), the dropped entry can return here: a frozen FibDoubling function, `lemma {:induction false} FibDoublingCorrect(n) ensures FibDoubling(n) == (Fib(n) as int, Fib(n + 1) as int)`, with milestones FibAdd and Doubling, probed by the drafter.
- Size: 14 medium (7 absorbed + 7 new) against a target of about 12. Each teaches something distinct. If 12 is required, the least costly cut is to merge crt_two_moduli into crt_uniqueness (CRT existence plus uniqueness, about 25 min, over the medium band) or to drop bignum_short_division (its loop pattern partly overlaps the bignum hards, but it is the only big-endian, MSD-first algorithm).
- GIVEN convention: problems ship proved code from earlier problems outside the spec regions under `// GIVEN (proved in <slug>)`. DESIGN.md does not describe this yet. Confirm it, add a line to §5 or §13, and check that guide_sync.py's spoiler check does not flag GIVEN code that is another problem's spec. BezoutExists (in prime_factorization_unique) is an author-proved lemma whose proof mirrors the extended_euclid solution. Is that acceptable as a cross-folder spoiler?
- Existing bugs in absorbed problems, all fixed in the entries and needing a refreeze: M06 (`f := Fib(n)` passes), M07 (`r := Pow(b, e)` passes), M29 (SumSat met by `t := 255`), M30 (ClearLowestSetBit met by its own ensures text, fixed with `BANNED: LowestSetBit`). M06/M07 are shared R10/R11, so check the Lean and Verus versions for the same shortcut. The compiled-spec-function pattern likely also affects E39 (NumDigits) and E44 (Eval). Should the whole Dafny track be audited in Phase 1?
- Frozen-algorithm pattern: sieve_of_eratosthenes freezes the algorithm as compiled functions in the spec region, so its hole is a lemma, not a method body. Confirm this is acceptable for Dafny hards.
- The brief's 'base conversion round trip' stays dropped. With unbounded ints, a radix-conversion spec can be met by evaluating to int and re-extracting digits, and the binary round trip is already M42 (topic 07).
- The bv8 <-> int bridge runs out of resource (re-probed at 10M), so no fixed-width problem here states int-level facts about bv values. A CPU-flags problem belongs in an all-bv form in topic 10.
- Not probed end to end: Sub, the Mul loops with Normalize, and MontMul (a single Redc call). The sieve, the k-moduli CRT fold, Add, RCancel and factorization uniqueness are now probed end to end at 5M, with GIVEN lemmas bodyless.

<details><summary>Reviewer's changes to the draft</summary>

- Replaced the easy warm-up divides_transitive with divides_linear_combination. Transitivity (two :| plus a product witness) nearly copies E42 EvenTimes. The linear-combination lemma introduces the same Divides predicate and is reused by extended_euclid (GIVEN), crt_uniqueness and EuclidPrime. Probed: it fails without the regrouping assert and verifies with it.
- Dropped the hard fibonacci_doubling: the topic 01 catalog's H006 ('Fast-doubling Fibonacci: isolating nonlinear steps') is the same problem. Added the hard prime_factorization_unique in its place: sorted prime factorizations with equal products are equal, via Euclid's lemma for primes from a Bezout certificate. Probed end to end at 5M (20 verified), including the GIVEN BezoutExists lemma.
- M29 byte_newtype: SumSat's spec is met by `t := 255` (probed). Changed it to `t as int == min(255, Sum(s))` with a ghost prefix Sum; the stub fails and a SatAdd loop verifies at 5M.
- M30 bit_tricks: ClearLowestSetBit is met by copying its ensures (`x ^ LowestSetBit(x)`, probed). Added `BANNED: LowestSetBit`; banned_hits' word boundaries make this safe.
- trial_division: changed the frozen SqrtCutoff to the d-free form (`forall d :: 2 <= d && d * d <= n ==> n % d != 0` implies IsPrime(n)). Probed: the stub fails, and the lemma plus the method verify at 5M. The sieve can now use it GIVEN as is.
- sieve_of_eratosthenes: proved end to end at 5M (16 verified). Corrected the milestones to the invariant that actually works (Inv with d*d <= k, StepInv, FromInv), made SqrtCutoff GIVEN, named the needed helpers (ModTrans, MulMono) and lowered the time to 60-90 min.
- crt_many_moduli: froze Prod in prefix form (the draft only said 'product'); probed the fold with the milestones assumed (verifies at 5M); the solution path now notes `M as nat` and the two seq-extensionality asserts.
- montgomery_reduction: made EuclidLemma GIVEN (proved in crt_uniqueness), since RCancel needs it. Replaced the vague fourth milestone with an explicit Certificate lemma. Re-probed RCancel (empty: out of resource; proof verifies at 5M).
- bignum_add_subtract: probed the Add loop (out of resource when monolithic, verifies at 5M with Push/Split/AddStep), and added Push and Split as a milestone in place of the vague DigitAt one.
- bignum_multiply: shipped ValuePrefix and ValueBound GIVEN instead of conditionally, gave Normalize an explicit carry out-parameter, and set the time to 90-120 min.
- extended_euclid: ships DividesLinear GIVEN, and the notes record the re-probed termination failure without `decreases b`.
- Modeling rules: GIVEN banners reference slugs, not IDs (the densify passes renumber IDs); the GIVEN inventory is listed; added Product as a shared definition; the ghost rule now names its exceptions (lemma-only functions, the frozen sieve); 'card' wording became GOAL/guide wording (BUILD_SPEC §3.9 has no REFERENCE card).
- features_checked: re-verified the Std absence, the bv bridge, the compiled-Fib shortcut and the ghost fix, the IsPrime boundary (!IsPrime(15) also fails empty; IsPrime(97) is automatic), the Crt2 and EuclidLemma stub failures, and the ExtGcd termination. Added the Divides -> % trap (runs out of resource even with a witness), and the sieve, CRT fold, Add, uniqueness, RCancel and M29/M30 probes. Removed the two FibDoubling entries along with the dropped problem.
- Scope: moved fast-doubling Fibonacci explicitly to topic 01 and added uniqueness of factorization.

</details>
