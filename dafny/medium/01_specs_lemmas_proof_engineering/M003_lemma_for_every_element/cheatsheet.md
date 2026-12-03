# M003 · Lemma for every element: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: recursive functions, lemmas with `requires`/`ensures`, sequences,
`forall` expressions in contracts. **New here:** writing an induction yourself as a recursive lemma
call (`{:induction false}`), induction on the distance between two arguments and its termination
measure, and the forall *statement*, which calls a lemma for every element or every pair.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M003` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | the lemma call (R1) or forall statement (R3, R4) that supplies it |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the arguments are not known to satisfy the callee's `requires` | guard the call (`if m < n { … }`, R2), or call it where the `requires` is known |
| value does not satisfy the subset constraints of 'nat' | an argument such as `n - 1` may be negative where a `nat` is expected | the same guard: under `if m < n`, `n - 1 >= 0` |
| cannot prove termination; try supplying a decreases clause | the recursive call does not make Dafny's default measure (the parameters in order) smaller | shrink the other argument, or add `decreases n - m` (R2) |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary element | call the lemma in the body, at that element (R3, R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Pow2Mono`

Statement: `Pow2(n) = 2^n` (recursively, `Pow2(n) = 2 * Pow2(n - 1)`). Prove that `m <= n` implies
`Pow2(m) <= Pow2(n)`. The lemma is marked `{:induction false}`, so the induction is yours to write.

### Induction as a recursive call

**R1 · a recursive lemma call `L(n - 1);` under `{:induction false}`** changes the **context**: the
lemma's `ensures` at `n - 1` becomes known at that point. That is the induction hypothesis, and the
lemma's own body is the induction step. Dafny normally tries induction on its own (the guide's
`R1_auto` verifies with an empty body); `{:induction false}` turns that off, so nothing is known
about smaller arguments until you call the lemma. The call is allowed because it terminates
(`n - 1 < n`). Placeholders: `Twice(n) = Twice(n - 1) + 2`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R1 `R1_twice(n - 1);` | ✗ postcondition `ensures Twice(n) == 2 * n` |
| probe `assert Twice(n - 1) == 2 * (n - 1);` | ✗ unknown |

The probe sits before the call: there the hypothesis is not known yet.

### Induction on the distance

**R2 · two-argument induction with `requires m <= n`, and `decreases e`.** The recursive call must
keep the `requires`, so it goes under `if m < n` (when `m == n` there is nothing to prove). It must
also terminate: `decreases e` changes the **goal list**, adding for every recursive call the goal
"`e` gets smaller and stays `>= 0`". Without a `decreases` line Dafny uses the lemma's parameters in
order (`m`, then `n`): a call at `(m, n - 1)` decreases that by itself, a call at `(m + 1, n)` does
not, so the guide's lemma names the distance `n - m`. Placeholders: `Tri(n) = Tri(n - 1) + n`,
`m n: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases n - m` | ✗ termination `if m < n { R2_tri_mono(m + 1, n); }` |
| off R2 `if m < n { R2_tri_mono(m + 1, n); }` | ✗ postcondition `ensures Tri(m) <= Tri(n)` |
| probe `R2_tri_mono(m + 1, n);` | ✗ precondition `R2_tri_mono(m + 1, n);` |

The probe is the call without the guard: when `m == n`, `m + 1 <= n` is false. In the exercise,
`Pow2(n)` unfolds to `2 * Pow2(n - 1)`, so the natural call shrinks `n`, and the default measure
accepts it.

## Part 2 · `SortedMap`

Statement: if `s` is sorted (every pair `i < j` has `s[i] <= s[j]`), then `MapPow2(s)`, the
sequence of `Pow2(s[i])`, is sorted too. `MapPow2`'s own `ensures` says
`MapPow2(s)[i] == Pow2(s[i])`, and the verifier knows that wherever `MapPow2(s)[i]` appears.

### A lemma for every element

**R3 · `forall x | R(x) ensures Q(x) { L(x); }`** (a forall *statement*) changes the **context**:
it proves `Q(x)` for an arbitrary `x` with `R(x)`, using its body, and afterwards
`forall x :: R(x) ==> Q(x)` is known. The body is where a lemma is called "for every element". An
ordinary call `L(t[0]);` gives the fact at one element only, and an `assert forall …` has nothing to
prove it with. Placeholders: `t: seq<nat>`, the lemma `R1_twice`.

| Experiment | Verifier |
|---|---|
| off R3 `R1_twice(t[k]);` | ✗ forall postcondition `forall k \| 0 <= k < \|t\| ensures Twice(t[k]) == 2 * t[k] {` |
| probe `assert forall k :: 0 <= k < \|t\| ==> Twice(t[k]) == 2 * t[k];` | ✗ unknown |

The probe sits before the forall statement: until the statement, the fact is not known.

### A lemma for every pair

**R4 · two bound variables, `forall i, j | 0 <= i < j < |t| ensures P(i, j) { … }`,** changes the
**context** the same way, for every pair. Inside the body the verifier knows `0 <= i < j < |t|`,
and a `requires` that quantifies over pairs is known at `(i, j)`: that is how a callee's
`requires` gets proved there. Placeholders: `t: seq<nat>` strictly increasing, the lemma
`R1_twice` called at both elements of the pair.

| Experiment | Verifier |
|---|---|
| probe `assert t[i] < t[j];` | ✓ known |
| off R4 `R1_twice(t[i]);` | ✗ forall postcondition `forall i, j \| 0 <= i < j < \|t\| ensures Twice(t[i]) + 2 <= Twice(t[j]) {` |
| off R4 `R1_twice(t[j]);` | ✗ forall postcondition `forall i, j \| 0 <= i < j < \|t\| ensures Twice(t[i]) + 2 <= Twice(t[j]) {` |

### Worked combination

**W1 · R2 + R3:** in a sorted `t`, `Tri` of every element is at most `Tri` of the last element. One
bound variable `k`; the sorted `requires` (all pairs) at `(k, |t| - 1)` gives
`t[k] <= t[|t| - 1]` (and `k = |t| - 1` is equality), so the body calls R2's two-argument lemma at
that pair.

| Experiment | Verifier |
|---|---|
| probe `assert t[k] <= t[\|t\| - 1];` | ✓ known |
| off W1 `R2_tri_mono(t[k], t[\|t\| - 1]);` | ✗ forall postcondition `forall k \| 0 <= k < \|t\| ensures Tri(t[k]) <= Tri(t[\|t\| - 1]) {` |

The exercise is W1 with two bound variables (R4) and `Pow2Mono` at the pair.

## Traps

- **`{:induction false}` is why the empty body fails.** Without it, Dafny proves `Pow2Mono` by
  automatic induction (as it proves the guide's `R1_auto`), and the exercise would teach nothing.
  With it, the only facts about smaller arguments are the ones your recursive call supplies.
- **A recursive call needs a guard.** Calling `Pow2Mono(m, n - 1)` unconditionally fails twice: its
  `requires m <= n - 1` is false when `m == n`, and `n - 1` is not a `nat` when `n == 0`.
- **Shrink `n`, not `m`.** Dafny's default termination measure for a lemma is its parameters in
  order. A call at `(m + 1, n)` gives "cannot prove termination" unless the lemma has
  `decreases n - m`.
- **A lemma call outside a forall statement is about one element.** To get a fact for every pair,
  the call goes inside `forall i, j | … ensures … { … }`, at `s[i]` and `s[j]`.
- **The forall statement's range should match the postcondition's** (`0 <= i < j < |s|`), so that
  the fact it leaves behind is exactly the postcondition.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the induction hypothesis at a smaller argument | `L(n - 1);` inside the lemma `L` | R1 |
| keep the recursive call's `requires` | `if m < n { L(m, n - 1); }` | R2 |
| induct on the distance `n - m` when growing `m` | `decreases n - m` before the body | R2 |
| a lemma's fact for every element | `forall k \| 0 <= k < \|t\| ensures Q(t[k]) { L(t[k]); }` | R3 |
| a lemma's fact for every pair | `forall i, j \| 0 <= i < j < \|t\| ensures P(i, j) { L(t[i], t[j]); }` | R4 |
| a pair `requires` at the current pair | nothing: inside the forall body it is known at `(i, j)` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
