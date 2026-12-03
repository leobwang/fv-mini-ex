# E024 · All powers positive: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas with `ensures`, calling a lemma (`L(x);` makes its
`ensures` at `x` known), sequences and indexing `s[i]`, `forall` expressions
(`forall n: nat :: P(n)`). **New here:** the forall *statement*, which runs a proof for every value
of a bound variable, with and without a range; and `assert forall … by { … }`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E024` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | a forall statement (R1, R2) or lemma call that supplies the missing fact |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary value of the bound variable | call the one-instance lemma at the bound variable inside the body |
| index out of range | `s[i]` with `i` not known to be in `0 .. \|s\| - 1` | a range `\| 0 <= i < \|s\|` on the forall statement (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it (for `assert … by`, the proof inside the block) |

---

## Part 1 · `AllPow2Pos`

Statement: `Pow2(n) = 2^n` (recursively, `Pow2(n) = 2 * Pow2(n - 1)`). `Pow2Pos(n)` already proves
`Pow2(n) > 0` for the `n` it is called at (Dafny proves it by automatic induction on its parameter).
Prove the universal statement `forall n: nat :: Pow2(n) > 0`, in a lemma with no parameter.

### A proof for every value

**R1 · `forall n: nat ensures Q(n) { L(n); }`** (a forall *statement*) changes the **context**: it
proves `Q(n)` for an arbitrary `n` by running its body for that `n` (here a call of the
one-instance lemma `L` at `n`), and afterwards `forall n: nat :: Q(n)` is known. A plain call
`L(n);` cannot do this: outside the statement there is no `n` to call it at. A lemma with no
parameter gets no automatic induction, so its `forall` postcondition is not proved by itself.
Placeholders: `Odd(n) = Odd(n - 1) + 2` (the odd numbers 1, 3, 5, …), the one-instance lemma
`OddIsOdd(n)` with `ensures Odd(n) % 2 == 1`.

| Experiment | Verifier |
|---|---|
| probe `assert forall n: nat :: Odd(n) % 2 == 1;` | ✗ unknown |
| off R1 `forall n: nat ensures Odd(n) % 2 == 1 { OddIsOdd(n); }` | ✗ postcondition `ensures forall n: nat :: Odd(n) % 2 == 1` |

The probe sits before the forall statement: until the statement, the universal fact is not known.

## Part 2 · `Pow2OfSeq`

Statement: for every index `i` of the sequence `s`, `Pow2(s[i]) > 0`.

### A proof for every index

**R2 · a range, `forall k | 0 <= k < |t| ensures Q(t[k]) { L(t[k]); }`,** changes the **context**
the same way, for the `k` in the range. Inside the body the verifier knows the range, so `t[k]` is a
legal index there; afterwards `forall k :: 0 <= k < |t| ==> Q(t[k])` is known. The body must prove
the `ensures`: without the call it fails with "possible violation of postcondition of forall
statement". Placeholders: `t: seq<nat>`, the lemma `OddIsOdd`.

| Experiment | Verifier |
|---|---|
| probe `forall k: int ensures Odd(t[k]) % 2 == 1 { OddIsOdd(t[k]); }` | ✗ index `forall k: int ensures Odd(t[k]) % 2 == 1 { OddIsOdd(t[k]); }` · ✗ index `forall k: int ensures Odd(t[k]) % 2 == 1 { OddIsOdd(t[k]); }` |
| probe `assert 0 <= k < \|t\|;` | ✓ known |
| probe `assert Odd(t[k]) % 2 == 1;` | ✗ unknown |
| off R2 `OddIsOdd(t[k]);` | ✗ forall postcondition `forall k \| 0 <= k < \|t\| ensures Odd(t[k]) % 2 == 1 {` |

The first probe is the statement without a range: `t[k]` is then out of range (once in the
`ensures`, once in the call). The last probe sits before the call: inside the body the fact is not
known until the lemma is called.

### Worked combination

**W1 · R1 inside `assert forall … by`: `assert forall n: nat :: Q(n) by { forall n: nat { L(n); } }`.**
The by-block holds the forall statement of R1. Two things are new here, and the exercise needs
neither: `assert F by { … }` (proves `F` with the block, then makes `F` known for the rest of the
lemma) and a forall statement with its `ensures` left out (allowed when the body is one lemma call:
Dafny takes the lemma's `ensures`). The universal fact is then known for the rest of the lemma, and
the verifier instantiates it at every `t[k]` by itself, with no ranged forall statement. Placeholders:
`t: seq<nat>`, the goal `(Odd(t[k]) + 1) % 2 == 0` for every index `k`.

| Experiment | Verifier |
|---|---|
| off W1 `forall n: nat { OddIsOdd(n); }` | ✗ assertion `assert forall n: nat :: Odd(n) % 2 == 1 by {` |
| probe `assert \|t\| > 0 ==> Odd(t[0]) % 2 == 1;` | ✓ known |

The exercise uses R1 for its first lemma and R2 for its second. W1's route works there too: once
`AllPow2Pos()` is proved, calling it makes `forall n: nat :: Pow2(n) > 0` known, and it applies at
every `s[i]`.

## Traps

- **A plain lemma call proves one instance.** `Pow2Pos(n);` needs an `n` that exists at that point.
  To get a fact for every `n`, call it inside a forall statement (R1).
- **Automatic induction works on parameters.** `Pow2Pos(n)` is proved with `{}` because Dafny tries
  induction on its parameter `n`. `AllPow2Pos()` has no parameter, so its empty body fails even
  though the statement is true.
- **The range is part of the statement.** Without `| 0 <= i < |s|`, `s[i]` gives "index out of
  range" inside the forall statement.
- **A forall statement with an empty body** gives "possible violation of postcondition of forall
  statement": the body is where the proof for one value goes.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `forall n :: Q(n)` from a lemma `L(n)` that proves one instance | `forall n: nat ensures Q(n) { L(n); }` | R1 |
| the same over the indices of a sequence | `forall i \| 0 <= i < \|s\| ensures Q(s[i]) { L(s[i]); }` | R2 |
| a universal fact in the middle of a proof | `assert forall n: nat :: Q(n) by { forall n: nat { L(n); } }` | W1 |
| leave out the forall statement's `ensures` | allowed when the body is one lemma call | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
