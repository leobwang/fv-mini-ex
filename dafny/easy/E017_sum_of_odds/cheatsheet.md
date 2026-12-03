# E017 · Sum of odd numbers: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions defined by `if … then … else`, `nat`, `ensures`, `assert`.
**New here:** lemmas, calling a lemma, a lemma that calls itself (proof by induction), the
`decreases` clause it is checked against, and `{:induction false}`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E017` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | call the lemma that supplies the missing fact (for induction: the lemma itself at `n - 1`) |
| cannot prove termination; try supplying a decreases clause | a recursive call is not on a smaller value of the `decreases` measure (by default `n` itself; see R2) | call on `n - 1`, not on `n` |
| value does not satisfy the subset constraints of 'nat' | an argument such as `n - 1` may be negative where a `nat` is needed | put the call inside `if n > 0 { … }` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `OddSumIsSquare`

Statement: `OddSum(n)`, the sum `1 + 3 + … + (2n - 1)` of the first `n` odd numbers, equals
`n * n`. `OddSum(n)` is defined from `OddSum(n - 1)` by adding the last odd number `2 * n - 1`.

### Calling a lemma

**R1 · a lemma call `L(e);`** changes the **context**: `L`'s `ensures`, with its parameter replaced
by `e`, is known after the call, at that argument and no other. A lemma is a method that only
proves: its `ensures` is the fact, its body the proof, and it runs no code. `Pow2Pos` has an empty
body `{}` because Dafny's **automatic induction** proves it. `{:induction false}` turns automatic
induction off for one lemma; the probe in `Pow2Pos`'s header adds it, and the empty body no longer
verifies. `R1_call` carries it so that automatic induction cannot stand in for the call.
Placeholders: `Pow2(n) = 2^n`, the helper `Pow2Pos(n)` with `ensures Pow2(n) >= 1`, `k: nat`.

| Experiment | Verifier |
|---|---|
| probe `{:induction false}` | ✗ postcondition `ensures Pow2(n) >= 1` |
| probe `assert Pow2(k + 1) == 2 * Pow2(k);` | ✓ known |
| probe `assert Pow2(k) >= 1;` | ✗ unknown |
| off R1 `Pow2Pos(k);` | ✗ postcondition `ensures Pow2(k + 1) >= 2` |
| probe `assert Pow2(2 * k) >= 1;` | ✗ unknown |

One unfolding of `Pow2` is known without help; the fact about `Pow2(k)` is not, until the call. After
the call it is known at `k` only, not at `2 * k`.

### Induction: a lemma that calls itself

**R2 · a lemma that calls itself on `n - 1`** changes the **context**: inside `if n > 0`, the call
`R2_geo(n - 1);` makes the lemma's own `ensures` at `n - 1` known. That is the **induction
hypothesis**. The verifier checks that the recursion terminates: a `decreases e` clause names a
value that must get smaller at each recursive call, and for a lemma on `n: nat` with none written,
Dafny picks `n` itself (`decreases n`). Here `n - 1 < n`, so the recursion is a proof by
induction. The case `n = 0` is the base case: there the definitions give the `ensures` directly.
One unfolding of `Geo` and `Pow2` (from `n` to `n - 1`) is known without any step. Placeholders: `Geo(n) = 1 + 2 + … + 2^(n-1)`, the statement
`Geo(n) + 1 == Pow2(n)`.

| Experiment | Verifier |
|---|---|
| probe `assert Geo(n) == Geo(n - 1) + Pow2(n - 1);` | ✓ known |
| probe `assert Geo(n - 1) + 1 == Pow2(n - 1);` | ✗ unknown |
| probe `R2_geo(n);` | ✗ termination `R2_geo(n);` |
| off R2 `R2_geo(n - 1);` | ✗ postcondition `ensures Geo(n) + 1 == Pow2(n)` |

The second probe is the induction hypothesis: unknown until the call. Calling the lemma on `n`
itself would assume what it is proving; Dafny rejects it as a recursion that may not terminate.

The exercise has R2's shape: the same `if n > 0 { … }` and one call on `n - 1`.

## Traps

- **`{:induction false}` is part of the spec.** Without it, Dafny's automatic induction would find
  this proof itself and the empty body would verify. It is on `OddSumIsSquare` so that you write the
  induction yourself (R1, R2). Do not remove it: the frozen spec region would change.
- **Call at `n - 1`, inside `if n > 0`.** Outside the `if`, `n - 1` may be negative: "value does not
  satisfy the subset constraints of 'nat'". Calling at `n` gives "cannot prove termination".
- **The induction hypothesis is a call, not a fact you can assume.** Before the call the fact at
  `n - 1` is unknown (R2's second probe).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a function at one argument | `L(e);`, where lemma `L` ensures it | R1 |
| keep Dafny from doing an induction by itself | `lemma {:induction false} L(n: nat)` | R1 |
| induction on `n` | `if n > 0 { L(n - 1); }` inside lemma `L` | R2 |
| the base case `n = 0` | nothing, when the definitions give it | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
