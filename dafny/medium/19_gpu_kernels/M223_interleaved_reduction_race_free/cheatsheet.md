# M223 · Interleaved-addressing reduction step is race-free: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes, sets and set
comprehensions, `forall` in specs, helper lemmas called from a proof. **New here:** the topic's
race model (Access, Conflict, RaceFree), `opaque` functions and `reveal`, a factoring step for
nonlinear arithmetic, and the `forall` statement that lifts a per-pair lemma to all pairs.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M223` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, with "Related location: this proposition could not be proved" at `forall a, b :: a in ph && b in ph ==> !Conflict(a, b)` | some pair of accesses in the phase could not be shown conflict-free: the verifier lacks a fact about their addresses | the missing address fact, lifted to all pairs (R3) |
| a postcondition could not be proved on this return path (related location: your helper's `ensures`) | the helper's fact does not follow from what is known; with an opaque function, usually a missing `reveal` | `reveal F();` (R1) |
| Verification out of resource | the verifier gave up, here on nonlinear arithmetic (products such as `s * t` of two variables) | a factoring `assert` (R2), and nonlinear facts kept in small helper lemmas |
| assertion might not hold | the asserted fact is not known there; on a factoring assert about `Base`/`Other`, their bodies are not revealed yet | `reveal` before it (R1) |

---

## Part 1 · `InterleavedRaceFree`

Statement: in one barrier phase of Harris's reduction kernel #2, with stride `s >= 1`, each active
thread `t` writes `sdata[Base(s, t)]` and reads
`sdata[Base(s, t)]` and `sdata[Other(s, t)]`, where `Base(s, t) = 2*s*t` and
`Other(s, t) = 2*s*t + s`. `InterleavedStep(s)` is the set of these accesses, built from three set
comprehensions (writes of Base, reads of Base, reads of Other). Prove that no two of them
conflict: different threads, same address, at least one a write. Every stride counts, not only
powers of two.

*Interleaved addressing* is Harris's name for this access pattern: thread `t` works on element
`2*s*t`, so the active threads touch every `2s`-th element and the element `s` past it, and the
working threads are spread across the whole array. A thread is *active* when
`0 <= t < BLOCK` and `Other(s, t) < BLOCK`. Harris's kernel guards with `2*s*t < blockDim.x`
instead; the model tightens that to "the read is in bounds", which is the same guard for the
power-of-two strides `s < BLOCK` the kernel runs (for `s = 3`, Harris's guard would let thread 21
read `sdata[129]`).

### Opaque addresses

**R1 · `reveal Lo();`** changes the **context**. An `opaque function` is a black box: the verifier
knows its signature (and `ensures`, if any) but not its body, not even on literals. After
`reveal Lo();` the body is known on every path below it. In the exercise `Base` and `Other` are
opaque, so the race lemma sees addresses as unknown numbers, and every arithmetic fact about them
is proved where you reveal them. Once revealed, `3*k*t == 3*k*u` with `k >= 1` gives `t == u` with
no further step. Placeholders: `k t u: int`, `Lo(k, t) = 3 * k * t`.

| Experiment | Verifier |
|---|---|
| probe `assert Lo(1, 2) == 6;` | ✗ unknown |
| off R1 `reveal Lo();` | ✗ postcondition `ensures t == u` |
| probe `assert Lo(k, t) == 3 * k * t;` | ✓ known |

### Nonlinear arithmetic

**R2 · `assert e == k * (f);` (a factoring step)** changes the **context**. A product of two
variables (`k * t`) is nonlinear arithmetic: the verifier has no complete method for it, and on a
goal like `3*k*t != 3*k*u + k` it searches until it runs out of resource. Asserting the
difference in factored form, `k` times a linear expression, gives it a shape it can finish:
`k * (3 * (t - u)) == k` with `k >= 1` would need `3 * (t - u) == 1`, which is linear and false.
The probe shows that the linear half is known already. The assert itself is a goal too, and the
verifier proves it by distributing the product. Placeholders: `k t u: int` with `k >= 1`.

| Experiment | Verifier |
|---|---|
| probe `assert 3 * (t - u) != 1;` | ✓ known |
| off R2 `assert 3 * k * t - 3 * k * u == k * (3 * (t - u));` | ✗ out of resource `lemma R2_factor(k: int, t: int, u: int)` |

### From one pair to all pairs

**R3 · `forall t, u | P(t, u) ensures Q(t, u) { L(t, u); }`** changes the **context**. A lemma call
`L(k, t, u)` gives its fact for ONE pair. The `forall` statement proves `Q` for an arbitrary pair
(its body runs once, on fresh `t` and `u`), and afterwards `forall t, u :: P(t, u) ==> Q(t, u)` is
known. The verifier then uses that fact at every pair of matching terms that comes up later,
including the threads behind two arbitrary accesses of a set, which no single call could name.
Without `| P(t, u)` the fact holds for all pairs. Placeholders: `k: int` with `k >= 1`, the lemma
`R1_reveal` as `L`.

| Experiment | Verifier |
|---|---|
| off R3 `forall t, u \| Lo(k, t) == Lo(k, u) ensures t == u { R1_reveal(k, t, u); }` | ✗ postcondition `ensures forall t, u :: Lo(k, t) == Lo(k, u) ==> t == u` |

### Accesses built by set comprehensions

**R4 · a hypothesis `x in (set t | R(t) :: F(t))`** changes the **context**: the verifier knows that
some `t` with `R(t)` produced `x == F(t)`, so it knows `x`'s fields in terms of that `t`. For a
goal "every pair in this set is fine" (`RaceFree`, the guide's `Clean`) it does this for both
members and every combination of comprehension parts by itself; you never name the `t`. What it
cannot do is compare two opaque addresses: that needs an address fact in the context (R1–R3). No
step: every probe is either known or unknown. Placeholders: `k: int`, `x: Op`.

| Experiment | Verifier |
|---|---|
| probe `assert x.store;` | ✓ known |
| probe `assert 0 <= x.who < N;` | ✓ known |
| probe `assert x.cell == Lo(k, x.who);` | ✓ known |
| probe `assert x.cell != Hi(k, x.who);` | ✗ unknown |

### Worked combination

**W1 · R3 + R1, R3 + R2:** a 3-way tree step, where worker `t` stores into `Lo(k, t) = 3*k*t` and
loads `Hi(k, t) = 3*k*t + k`, is `Clean`. Two different workers clash only when two store
addresses are equal (ruled out by "`Lo` is injective", R1 lifted by R3) or a store address equals
a load address (ruled out by `Lo(k, t) != Hi(k, u)`, R2 lifted by R3 with `Lo` and `Hi` revealed).
With both facts in the context, R4 does the rest.

| Experiment | Verifier |
|---|---|
| off W1 `forall t, u \| Lo(k, t) == Lo(k, u) ensures t == u { R1_reveal(k, t, u); }` | ✗ postcondition `ensures Clean(TernaryStep(k))` |
| off W1 `forall t, u ensures Lo(k, t) != Hi(k, u) { reveal Lo(), Hi(); R2_factor(k, t, u); }` | ✗ postcondition `ensures Clean(TernaryStep(k))` |

The exercise has one more comprehension part than W1 (every thread also reads its own Base
address). Work out which of the two facts covers it.

## Traps

- **Opaque means nothing is known.** Without `reveal Base();` the verifier cannot even evaluate
  `Base(1, 1)`. Put each `reveal` where the arithmetic is done: in a helper lemma, or inside a
  `forall` statement's body as W1 does. A `reveal` in the race lemma is harmless next to the two
  lifted facts, but it does not replace them (next trap).
- **A reveal alone runs out of resource.** With only `reveal Base(), Other();` in
  `InterleavedRaceFree`, the verifier faces nonlinear arithmetic over every pair of accesses at
  once and gives up. The same happens to a `forall` statement that reveals inside its body but
  skips the factoring step. What it needs is the two address facts, each stated for a generic
  pair of threads with the factoring step (R2) where the arithmetic is nonlinear. Small helper
  lemmas lifted by `forall` (R3) are the clearest way to give it them.
- **`2*s*t != 2*s*u + s` needs the factoring step** (R2); without it the helper runs out of
  resource. Injectivity of `Base` needs none once `Base` is revealed.
- **One call is one pair.** `BaseNotOther(s, 0, 0);` (or any single call) in the race lemma leaves
  the same postcondition error as no call: the pairs that matter are the threads behind two
  arbitrary accesses, so the fact must be lifted with a `forall` statement (R3).
- **No power-of-two reasoning.** Harris's kernel runs `s = 1, 2, 4, …`, but the statement is for
  every `s >= 1` (`s = 3` included), with the guard `Other(s, t) < BLOCK` keeping reads in bounds.
  The proof needs only "`s` times an odd number is not 0".
- **Race freedom is about the phase, not the order.** The proof never runs the threads. It is
  the license for later problems to run the phase synchronously: every thread reads memory as it
  was before the phase, and all writes land together.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact (usually an address
  fact, or a `reveal`).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the body of an opaque function | `reveal Base();` or `reveal Base(), Other();` | R1 |
| a nonlinear fact about `s * t` | an `assert` of the difference in factored form, `X - Y == s * (…)` | R2 |
| a per-pair lemma as a fact about all pairs | `forall t, u \| P(t, u) ensures Q(t, u) { L(s, t, u); }` | R3 |
| "different threads, different addresses" | `forall t, u \| Addr(s, t) == Addr(s, u) ensures t == u { … }` | R3 |
| "a write address is never a read address" | `forall t, u ensures W(s, t) != R(s, u) { … }` | R3 |
| race freedom of a phase built from comprehensions | put the address facts in the context; the pair cases follow | R4, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
