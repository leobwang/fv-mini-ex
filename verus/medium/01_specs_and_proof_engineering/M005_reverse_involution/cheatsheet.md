# M005 · Reverse is an involution: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, lemma calls. `Seq<int>` with `len`, `s[i]`, `push`, `drop_last`, `last` and `+`
(concatenation); `seq![x]` is the one-element sequence `[x]`. **New here:** a proof fn that calls
itself (induction), facts about `seq![x] + t` (a new first element) for a spec fn that peels off
the last element, and inventing a helper lemma general enough to be proved by induction.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M005` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the verifier knows at the end does not imply that clause | the recursive call (R1), a sequence fact (R2, R3), or a helper call (W2) |
| assertion failed | the asserted fact is not known there | the step that would supply it, placed above the `assert` |
| recursive function must have a decreases clause | a proof fn calls itself but has no `decreases` | `decreases s.len(),` before the body's `{` (R1) |
| could not prove termination | a recursive call does not make the `decreases` measure smaller | call on a smaller argument, such as `s.drop_last()` (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

The `ensures` clauses here are single equations between sequences, so a failed postcondition shows
no ✔/✘ tree. Instead, `note: diagnostics via expansion` repeats the clause as the verifier sees it,
followed by `datatype is opaque here`. On the stub, `./check verus M005` prints
`rev(rev(old(s))) =~= old(s)`; a helper whose step is missing prints, e.g.,
`rev(empty().push(old(x)).add(old(t))) =~= rev(old(t)).push(old(x))`. Read it this way:

| In the note | Read it as |
|---|---|
| `=~=` | the `==` you wrote: an equation between sequences is shown as extensional equality |
| `empty().push(x)` | `seq![x]` |
| `a.add(b)` | `a + b` on sequences |
| `old(t)` | the parameter `t` as it was passed in |
| `datatype is opaque here` | the verifier did not look inside the sequences; not a separate error, only a remark on the failed clause above it |

---

## Part 1 · `lemma_rev_rev`

Statement: `rev(s)` reverses `s`, defined by peeling off the last element:
`rev(s) == seq![s.last()] + rev(s.drop_last())` for nonempty `s`, and `rev(s) == s` for empty `s`.
Prove `rev(rev(s)) == s` for every `s: Seq<int>`.

### Induction

**R1 · a proof fn that calls itself** is a proof by induction. `decreases s.len()` changes the
**goal list**: every recursive call must make `s.len()` smaller (and keep it `>= 0`). The call
`r1_nonneg(s.drop_last());` changes the **context**: its `ensures` at `s.drop_last()` become known
(the induction hypothesis), and its `requires` at `s.drop_last()` become a goal. The
`if s.len() > 0` is the case split: the empty case is the base case and calls nothing. The spec
region of `lemma_rev_rev` ends before the body, so its `decreases` goes on its own line after
`// END SPEC`. Placeholders: `total(s)`, the sum of the elements of `s`; `s: Seq<int>` with all
elements `>= 0`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases s.len(),` | ✗ termination `proof fn r1_nonneg(s: Seq<int>)` |
| probe `assert(total(s.drop_last()) >= 0);` | ✗ unknown |
| probe `r1_nonneg(s);` | ✗ termination `r1_nonneg(s);` |
| off R1 `r1_nonneg(s.drop_last());` | ✗ postcondition `total(s) >= 0,` |
| probe `assert(0 <= total(s.drop_last()));` | ✓ known |

The first probe sits above the call: the fact about the shorter sequence is not known until the
call supplies it. The second calls the lemma on `s` itself, which does not shrink the measure.

### A new first element

**R2 · `seq![a] + u` and its `drop_last`.** `seq![a] + u` is `u` with `a` in **front**;
`u.push(a)` puts `a` at the end. A spec fn that peels off the last element unfolds
`total(seq![a] + u)` to `total((seq![a] + u).drop_last()) + u.last()`. The verifier does not, by
itself, connect that argument to `seq![a] + u.drop_last()`, the sequence a recursive call would
talk about. `assert((seq![a] + u).drop_last() =~= seq![a] + u.drop_last());` changes the
**context**: Verus proves the two sequences equal element by element (extensionality: same length,
same element at every index), and afterwards they are equal, so the two `total(..)` terms are the
same term. Asserting the fact with `==` works here too: an asserted `==` between sequences is also
proved element by element. Merely mentioning `seq![a] + u.drop_last()` does not help: in place of
the step, `assert(total(seq![a] + u.drop_last()) == total(seq![a] + u.drop_last()));` still leaves
the postcondition unproved. Placeholders: `a: int`, `u: Seq<int>` with
`u.len() > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert((seq![a] + u)[0] == a);` | ✓ known |
| probe `assert((seq![a] + u).last() == u.last());` | ✓ known |
| probe `assert(total(seq![a] + u) == total((seq![a] + u).drop_last()) + u.last());` | ✓ known |
| probe `assert((seq![a] + u).drop_last() == seq![a] + u.drop_last());` | ✓ known |
| off R2 `assert((seq![a] + u).drop_last() =~= seq![a] + u.drop_last());` | ✗ postcondition `total(seq![a] + u) == total(seq![a] + u.drop_last()) + u.last(),` |

The probes show that the pieces are there (the first element, the last element, the one-level
unfolding). The equality of the two sequences is proved only when an assert states it (the `==`
probe does, so it verifies); Verus then checks it element by element. Without such an assert the
two `total(..)` terms stay unrelated.

**R3 · the empty case.** With `u` empty, `seq![a] + u` has one element, and unfolding `total` gives
`total(seq![a].drop_last()) + a`. `assert(seq![a].drop_last() =~= u);` changes the **context**:
that argument is `u` itself. Each `total(..)` term unfolds only **one level** (fuel 1), so
`total(seq![a]) == a` is not known by itself: it needs `total` of the empty sequence unfolded too.
Stating the fact with `total(u)` on both sides avoids that: both sides then contain the same
`total(u)`. The exercise's `rev` behaves the same way. Placeholders: `a: int`, `u: Seq<int>` with
`u.len() == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(total(seq![a]) == a);` | ✗ unknown |
| off R3 `assert(seq![a].drop_last() =~= u);` | ✗ postcondition `total(seq![a] + u) == a + total(u),` |

### Worked combinations

**W1 · R1 + R2 + R3:** a lemma about `total` of a sequence with a new first element,
`total(seq![a] + u) == a + total(u)`, by induction on `u.len()`. Base (`u` empty): R3. Step: the
recursive call on `u.drop_last()` (R1), and R2 to connect `(seq![a] + u).drop_last()` with
`seq![a] + u.drop_last()`. The parameters `a` and `u` are free: the lemma is more general than any
one use, and that is what lets the recursive call work on `u.drop_last()` while `a` stays in front.

| Experiment | Verifier |
|---|---|
| off W1 `assert(seq![a].drop_last() =~= u);` | ✗ postcondition `total(seq![a] + u) == a + total(u),` |
| off W1 `w1_total_front(a, u.drop_last());` | ✗ postcondition `total(seq![a] + u) == a + total(u),` |
| off W1 `assert((seq![a] + u).drop_last() =~= seq![a] + u.drop_last());` | ✗ postcondition `total(seq![a] + u) == a + total(u),` |

**W2 · a general lemma called at the terms an unfolding produces.** `rot(s)` moves the last element
to the front: it unfolds to `seq![s.last()] + s.drop_last()`, a sequence with a new first element.
W1 at `a = s.last()`, `u = s.drop_last()` says what `total` does to it, and `total(s)` unfolds to
`total(s.drop_last()) + s.last()`: the two sides meet. The skill is reading the unfolded goal and
choosing the arguments of the call from it.

| Experiment | Verifier |
|---|---|
| probe `assert(total(rot(s)) == s.last() + total(s.drop_last()));` | ✗ unknown |
| off W2 `w1_total_front(s.last(), s.drop_last());` | ✗ postcondition `total(rot(s)) == total(s),` |

The exercise combines them. Its helper is a W1 for `rev`: what `rev` does to `seq![x] + t`, in
terms of `rev(t)`. Its main lemma is an induction (R1) whose step calls that helper at the terms
`rev(s)` unfolds to, like W2.

## Traps

- **Helpers you add go outside the spec block, and each needs its own `decreases`** (R1). The spec
  region of `lemma_rev_rev` stops after `ensures`: write `decreases s.len(),` on the next line,
  after `// END SPEC`.
- **Induct on a statement general enough to recurse on.** `rev(rev(s)) == s` alone gives an
  induction hypothesis about `rev(rev(s.drop_last()))`, but unfolding produces `rev` of a sequence
  with a new first element. The helper about `seq![x] + t`, with `x` and `t` free, is the missing
  link (W1, W2).
- **`seq![x] + t` puts `x` first; `t.push(x)` puts it last.** `rev` peels off the last element, so
  `(seq![x] + t).drop_last()` has to be identified with `seq![x] + t.drop_last()` (R2).
- **Each spec fn term unfolds one level.** `rev` of a one-element sequence does not reduce to that
  sequence by itself (R3's probe shows the same for `total`). State the helper with `rev(t)` on both
  sides, and the empty case needs only `seq![x].drop_last() =~= t`.
- **The last link is free.** `s.drop_last().push(s.last()) == s` is known without an assert in this
  exercise.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.
  A proof that runs out of resources needs another helper or `=~=` assert, not a bigger budget.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence | `decreases s.len(),` and, for `s.len() > 0`, `lemma(s.drop_last());` | R1 |
| unfold a last-element spec fn on `seq![a] + u` | `assert((seq![a] + u).drop_last() =~= seq![a] + u.drop_last());` | R2 |
| the empty case of a front-insertion fact | `assert(seq![a].drop_last() =~= u);` | R3 |
| what `f` does to a new first element | a helper lemma over free `a`, `u`, by induction on `u.len()` | W1 |
| use the helper | call it at the terms the goal unfolds to | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
