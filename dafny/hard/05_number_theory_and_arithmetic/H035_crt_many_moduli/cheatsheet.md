# H035 · Chinese remainder for k pairwise-coprime moduli: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method **Rn_…**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices, `:|` with one variable, method calls. From prefix_sums: the unfolding step
`assert s[..k + 1][..k] == s[..k];`. From division_is_unique: what the verifier knows about `/`
and `%`, and the mod toolkit. From crt_two_moduli: `Crt2` and its helper `RemByProduct`. From
extended_euclid: `ExtGcd`. **New here:** one `:|` naming two witnesses and a witness `assert` for
a two-variable `exists`; an induction lemma on a sequence prefix under `{:induction false}`; a
lemma stated for a product used at a `Divides` witness; a loop that grows a value over the
prefixes of a sequence, with the step that makes `s[..|s|]` read as `s`; a `forall` statement
whose body chains two lemma calls; that forall statement inside a loop body, re-proving a
per-index invariant after the running value changes; and a ghost certificate versus a compiled
one.

**Symbols.** Integers only: no `real` anywhere. `ms` is a sequence of moduli, each `>= 2`, and
`rs` a sequence of target remainders of the same length. `Coprime(a, b)` says there are integers
`u, v` with `a * u + b * v == 1` (a *Bezout certificate*). It is an `exists`, so `u, v` are
ghost: specs and proofs may use them, compiled code may not. The moduli are *pairwise coprime*:
`Coprime(ms[i], ms[j])` for every `i < j`. `Prod(ms)` is their product (`Prod([]) == 1`), defined
by peeling the LAST element. `Divides(d, n)` says `n == d * k` for some integer `k` (an `exists`,
not `n % d == 0`; `d` may be 0 or negative). The *Chinese remainder theorem* (CRT) for `k` moduli:
there is an `x` in `0 .. Prod(ms) - 1` with `x % ms[i] == rs[i] % ms[i]` for every `i`. Dafny's
`/` and `%` are Euclidean: `x % m` is in `0 .. m - 1` for `m > 0` even when `x < 0`
(`-7 / 3 == -3`, `-7 % 3 == 2`; C gives `-2` and `-1`).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` / the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H035` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (L) | the verifier gave up on `L` within the resource limit. The statement may well be true: typically a nonlinear fact or a remainder fact is missing. The error points at the name, not at a line | the missing lemma call (R3, R5); one nonlinear fact per helper lemma |
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and a line inside `Coprime` or `Divides`) | what is known at the end does not imply that `ensures`; for an `exists` predicate, usually the witness terms are not in the proof | a witness `assert` (R1), the recursive call (R2), or the step after the loop (R4) |
| a precondition for this call could not be proved | the callee's `requires` is not known at these arguments | the call that supplies it first (R2, R5); for `Crt2`, a certificate in the right order |
| assertion might not hold | the asserted fact is not known there; a witness `assert` about `Prod(s[..i])` usually lacks the unfolding step | the unfolding step (R4); recheck the algebra |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `exists` behind a `:\|` is not known | the lemma call that proves it, before the `:\|` |
| this invariant could not be proved to be maintained by the loop | invariant + one pass of the body do not give the invariant again | the unfolding step for `Prod(ms[..i + 1])` (R4) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` at the arbitrary `j` | the missing call in the body (R5, W1) |
| result of operation might violate subset type constraint for 'nat' | `M as nat` where `M >= 0` is not known | the invariant `0 <= x < M` |
| out-parameter 'x', which is subject to definite-assignment rules, might be uninitialized at this return point | the method never assigns `x` (the stub's first error) | assign `x` |
| ghost variables such as u are allowed only in specification contexts (a **resolution** error: nothing is verified until it is gone) | a ghost value, such as one named by `ghost var u, v :\| …`, is passed to the compiled method `Crt2` | compiled coefficients from `ExtGcd` |

---

## Part 1 · `CoprimeProduct` (milestone)

Statement: if `a` and `b` are each coprime to `c`, so is `a * b`.

### Two witnesses at once

**R1 · `var a, b :| P(a, b);` and a witness `assert P(t1, t2);`** change the **context**. One `:|`
names both witnesses of a known two-variable `exists`; afterwards `P(a, b)` is known about them,
and nothing else. To prove a two-variable `exists`, both terms must be in the proof: assert the
body at them. The verifier checks the polynomial identity by itself, but it never invents the
terms. In the exercise both requires are unpacked this way, and the product of the two
certificates gives a new one: `a * b` times some `U` plus `c` times some `V` is `1`. More than one
`V` works. The same witness move proves `Coprime(1, c)` (in `ProdCoprime`) and unpacks the
certificate in `GcdIsOne`. Placeholders: `TwoSq(n)` says `n` is a sum of two squares; from
`TwoSq(n)` the lemma proves `TwoSq(2 * n)` with the witnesses `a + b` and `a - b`.

| Experiment | Verifier |
|---|---|
| probe `assert n == a * a + b * b;` | ✓ known |
| off R1 `assert 2 * n == (a + b) * (a + b) + (a - b) * (a - b);` | ✗ postcondition `ensures TwoSq(2 * n)` |

## Part 2 · `ProdCoprime` (milestone)

Statement: if every element of `s` is coprime to `c`, so is `Prod(s)`.

### Induction on a sequence prefix

**R2 · a recursive call `L(s[..|s| - 1]);` in a `{:induction false}` lemma** changes the
**context**: `L`'s `ensures` at the prefix becomes known, the induction hypothesis. The call's
`requires` at the prefix is a goal, and an elementwise `requires` on `s` holds for the prefix by
itself. `F(s)` unfolds to `F(s[..|s| - 1])` and the last element with no step, because `s` is the
whole sequence. With `{:induction false}` the hypothesis exists only where you call it: before the
call it is unknown. In the exercise the empty case is a witness `assert` (R1), and the other case
is the recursive call, then `CoprimeProduct` at the prefix's product and the last element.
`FactorOfPrefix` uses the same call on a shorter prefix `ms[..i - 1]`. Placeholders: `Total(s)`,
the sum of `s`, peeled like `Prod`; every element is `>= 1`, and the lemma proves
`Total(s) >= |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(s) == Total(s[..\|s\| - 1]) + s[\|s\| - 1];` | ✓ known |
| probe `assert Total(s[..\|s\| - 1]) >= \|s\| - 1;` | ✗ unknown |
| off R2 `R2_fold_induction(s[..\|s\| - 1]);` | ✗ postcondition `ensures Total(s) >= \|s\|` |

The second probe sits before the call: the hypothesis is not known yet.

## Part 3 · `GcdIsOne` (milestone)

Statement: a positive common divisor `g` of two coprime numbers is `1`.

No new entry. Unpack the certificate of `Coprime(a, b)` (R1). One GIVEN `DividesLinear` call at that
certificate puts "`g` divides `a * u + b * v`", which is `1`, in context. With `g > 0` the verifier
concludes `g == 1` by itself. Without the call: "Verification out of resource (GcdIsOne)". The
lemma is what makes `ExtGcd`'s result usable in `CrtAll`: `ExtGcd` returns a certificate for its
`g`, and `GcdIsOne` says that `g` is `1`.

## Part 4 · `FactorOfPrefix` (milestone)

Statement: for `j < i`, the modulus `ms[j]` divides `Prod(ms[..i])`.

No new entry: induction on `i` (R2), with prefix_sums' unfolding step first, as in R4's loop body:
`Prod(ms[..i])` unfolds to `Prod(ms[..i - 1]) * ms[i - 1]` only after
`assert ms[..i][..i - 1] == ms[..i - 1];`. Then two cases, each a witness `assert` (R1): `j` is the
last index, or the recursive call gives a witness for the shorter prefix, named with `:|`.
Without the unfolding step both witness asserts fail ("assertion might not hold"); without the
recursive call the `:|` fails ("cannot establish the existence of LHS values that satisfy the
such-that predicate").

## Part 5 · `ResidueTransfer` (milestone)

Statement: if `m > 0` divides `M > 0` and `x % M == y % M`, then `x % m == y % m`.

### A lemma for a product, used at a witness

**R3 · `var k :| N == p * k;`, then a lemma stated for the product `p * k`** changes the
**context**. After the `:|` the verifier rewrites `N` as `p * k` wherever it needs to, so the
lemma's `ensures` about `p * k` is about `N`. From `N > 0` and `p > 0` it also knows `k > 0`, the
lemma's other `requires`, with no step. Without the call, a remainder fact about `N` runs out of
resource, even written as `(p * k) % p`. In the exercise the lemma is the GIVEN `RemByProduct`,
called at `m` and `k` once for `x` and once for `y`: both `x % m` and `y % m` are then the same
number `% m`. Placeholders: `N > 0`, `p > 0` with `Divides(p, N)`; the guide's `QuotOfProduct(a,
b)` gives `(a * b) / a == b` and `(a * b) % a == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert k > 0;` | ✓ known |
| probe `assert (p * k) % p == 0;` | ✗ out of resource `lemma R3_lemma_at_witness(N: int, p: int)` |
| off R3 `QuotOfProduct(p, k);` | ✗ out of resource `lemma R3_lemma_at_witness(N: int, p: int)` |

## Part 6 · `CrtAll`

Statement: for pairwise-coprime moduli `ms`, each `>= 2`, return `x` in `0 .. Prod(ms) - 1` with
`x % ms[i] == rs[i] % ms[i]` for every `i`. One loop over the moduli keeps the answer `x` for the
prefix and the prefix's product `M`; each pass merges `x` (modulo `M`) with `rs[i]` (modulo
`ms[i]`) by `Crt2`.

### A value grown over the prefixes of a sequence

**R4 · a `for` loop over a sequence with `invariant t == F(s[..i])`** changes the **goal list**:
the invariant at `i = 0`, kept by one pass, and the code after the loop from it at `i = |s|`. Two
extensionality steps make it go through. In the body, `F(s[..i + 1])` unfolds to `F(s[..i])` only
after `assert s[..i + 1][..i] == s[..i];`. After the loop the invariant is about `s[..|s|]`, and
the `ensures` about `s`: the verifier treats `F(s[..|s|])` and `F(s)` as different terms until
`assert s[..|s|] == s;`. In the exercise `F` is `Prod`, and the step in the body goes just before
`x, M := x', M * ms[i];`. Placeholders: `Total(s)` as in R2, computed by a running sum `t`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(s[..i + 1]) == Total(s[..i]) + s[i];` | ✗ unknown |
| off R4 `assert s[..i + 1][..i] == s[..i];` | ✗ invariant maintained `invariant t == Total(s[..i])` |
| probe `assert t == Total(s[..\|s\|]);` | ✓ known |
| probe `assert t == Total(s);` | ✗ unknown |
| off R4 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures t == Total(s)` |

### Keeping the old residues

**R5 · `forall j | R(j) ensures Q(j) { L1(…); L2(…); }`** changes the **context**: afterwards
`forall j :: R(j) ==> Q(j)` is known. The body proves `Q` at one arbitrary `j`, and may chain
calls: the first call's `ensures` supplies the second call's `requires`. With two statements in
the body the `ensures` is required; without it Dafny concludes nothing and warns, which fails the
checker. In the exercise `j` ranges over the earlier indices, `Q(j)` is the residue clause for the
new `x'`, and the two calls are `FactorOfPrefix` (so `ms[j]` divides `M`) and then
`ResidueTransfer` (so `x'` and `x` agree modulo `ms[j]`). Placeholders: `s` with
`TwoSq(s[j])` for every `j`; R1's lemma called twice gives `TwoSq(4 * s[j])`.

| Experiment | Verifier |
|---|---|
| off R5 `R1_two_witnesses(s[j]);` | ✗ precondition `R1_two_witnesses(2 * s[j]); // ◀ R5` |
| probe `assert TwoSq(2 * s[j]);` | ✓ known |
| off R5 `R1_two_witnesses(2 * s[j]);` | ✗ forall postcondition `forall j \| 0 <= j < \|s\| ensures TwoSq(4 * s[j]) {` |

### A compiled certificate

`Crt2` is a method, so its arguments must be compiled values. `ProdCoprime` says `M` and `ms[i]`
are coprime, but that is a ghost `exists`. The GIVEN `ExtGcd(M, ms[i])` computes `g, u, v` with
`M * u + ms[i] * v == g`, and `GcdIsOne` says `g == 1`, so `u, v` are the certificate `Crt2`
needs, in that order. `ghost var u, v :| …` names the coefficients but they stay ghost: passing
them to `Crt2` is rejected before verification.

### Carrying per-index facts through a loop

**W1 · R4 + R5 (+ R1): a forall statement inside the loop body.** The loop's per-index invariant
`forall j :: 0 <= j < i ==> P(w, j)` is about the running value `w`. A pass makes a new value
`w'`, so the facts the invariant gives are about the old `w`, and the invariant at `i + 1` needs
them about the new one. The verifier does not carry them over by itself when a lemma call is
needed per `j`: the forall statement in the body re-proves `P(w', j)` at one arbitrary `j`, with
the invariant's fact at the old `w` known inside it (the second probe). The new position `i` gets
its fact separately. Without the forall statement: "this invariant could not be proved to be
maintained by the loop", on the per-index invariant. In the exercise `w` is `x`, `w'` is the
`Crt2` result `x'`, `P` is the residue clause, the body chains `FactorOfPrefix` and
`ResidueTransfer`, and the new position's residue comes from `Crt2`'s `ensures`. Placeholders: a
sequence `s` of sums of two squares; `w` is built one entry per pass, and each pass first doubles
every earlier entry (`seq(n, f)` is the sequence `f(0), ..., f(n - 1)`), then appends `s[i]`.
R1's lemma makes a doubled entry a sum of two squares again.

| Experiment | Verifier |
|---|---|
| probe `assert forall j :: 0 <= j < i ==> TwoSq(w'[j]);` | ✗ unknown |
| probe `assert TwoSq(w[j]);` | ✓ known |
| off W1 `R1_two_witnesses(w[j]);` | ✗ forall postcondition `forall j \| 0 <= j < i ensures TwoSq(w'[j]) {` |

The first probe sits before the forall statement: the doubled entries are not known yet.

`CrtAll` uses the entries in this order: R4 for the loop and its two extensionality steps, then in
the body `ProdCoprime`, `ExtGcd`, `GcdIsOne`, `Crt2`, R5 inside the loop as in W1 for the old
residues, and R4 again after the loop.

## Traps

- **"Out of resource" is the expected first error in this topic.** It does not mean the statement
  is false: the verifier gave up. The fix is one nonlinear fact per lemma, a case split, or a
  regrouping `assert`. Here: the loop body with any one of its lemma calls missing, or without the
  forall statement, runs out of resource on `CrtAll`.
- **"Could not be proved" does not mean false** either. It means the verifier found no proof with
  what it knows: look for the missing fact.
- **Ghost certificate, compiled call.** The `u, v` inside `Coprime` are ghost. `ExtGcd` computes
  compiled ones. A plain `var u, v :| M * u + ms[i] * v == 1;` (after `ProdCoprime`) also verifies,
  and Dafny 4.11 compiles it to a search over all pairs of integers in growing ranges: correct,
  but the search grows with the size of the coefficients, while `ExtGcd` takes a few division
  steps. Use `ExtGcd`.
- **Certificate order.** `ExtGcd(ms[i], M)` returns `ms[i] * u + M * v == g`, the roles swapped:
  `Crt2(x, rs[i], M, ms[i], u, v)` then fails with "a precondition for this call could not be
  proved". Swap `u` and `v` too, or call `ExtGcd(M, ms[i])`.
- **`{:induction false}` on two milestones.** `ProdCoprime` and `FactorOfPrefix` carry it, so the
  induction hypothesis is only the recursive call you write (R2). The milestones are yours to
  change: without the attribute Dafny inducts by itself, and `ProdCoprime` verifies with no
  recursive call. `FactorOfPrefix` still needs its call, because the `:|` after it needs the
  hypothesis as a fact on that line.
- **`s[..|s|]` is not `s` to a function.** After the loop the invariant says
  `M == Prod(ms[..|ms|])`; the `ensures` needs `Prod(ms)`. Write `assert ms[..|ms|] == ms;` (R4).
- **`0 <= x < M` does two jobs.** It is the bound in the `ensures`, and it says `M > 0`, which
  `M as nat`, `Crt2` and `ResidueTransfer` need.
- **Euclidean, not truncating.** `-7 % 3 == 2` and `-7 / 3 == -3` in Dafny; C, Java and Rust give
  `-1` and `-2`. That is why `Crt2` returns a value in range even when some `rs[i] < 0`.
- **A positive divisor in every `requires`.** Each `%` here has a modulus `>= 2`, or `M > 0`, in
  scope, and every toolkit call must prove it at its arguments. Your helpers need those `requires`
  too.
- **No standard library.** `import opened Std.Arithmetic.DivMod` gives "module Std does not exist"
  under the checker's flags. The toolkit, `ExtGcd` and `Crt2` are GIVEN, under banners naming the
  problems that proved them.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name both witnesses of a two-variable `exists` | `var u, v :\| a * u + b * v == 1;` | R1 |
| prove `Coprime(p, q)` | `assert p * U + q * V == 1;` with your terms `U`, `V` | R1 |
| induction on a sequence prefix | `{:induction false}` and `L(s[..\|s\| - 1]);` in the nonempty case | R2 |
| unfold `Prod(ms[..i])` one element | `assert ms[..i][..i - 1] == ms[..i - 1];` | R4 |
| use a lemma about `m * k` for `M` with `Divides(m, M)` | `var k :\| M == m * k;` then the call at `m, k` | R3 |
| `x % m == y % m` from `x % M == y % M` and `m` divides `M` | `RemByProduct` at `m, k` for `x` and for `y` | R3 |
| a value built over the prefixes of `ms` | `for i := 0 to \|ms\|` with `invariant M == Prod(ms[..i])` | R4 |
| the loop's last value is about `ms`, not `ms[..\|ms\|]` | `assert ms[..\|ms\|] == ms;` after the loop | R4 |
| re-establish a per-index invariant after `x` changes | `forall j \| 0 <= j < i ensures … { L1(…); L2(…); }` in the loop body | R5, W1 |
| a compiled certificate for `Crt2` | `var g, u, v := ExtGcd(M as nat, ms[i] as nat);` then `GcdIsOne` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
