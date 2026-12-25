# E067 · Higher-order spec predicate: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `assert`, `forall`
over `int`, `Seq<int>` with `s.len()` and `s[i]`. E039 (*Double every element*): a spec closure
`|x: u32| …` as an argument of a vstd function. **New here:** `spec_fn(A) -> B` as the type of a
`spec fn` or `proof fn` parameter, applying such a parameter as `p(x)`, and passing your own
closures (which may use variables of the surrounding code) to it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E067` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one lemma's `ensures`) | your `all` does not mean "p holds at every position of s": the stub `false` fails `all_intro` and `all_above`, `true` fails `all_elim` | the body of the SKELETON (R1) |
| postcondition not satisfied on `all_weaken` only | the right meaning, but `#[trigger]` was put on `p(s[i])`, so the forall never fires | delete the `#[trigger]` and let Verus choose `s[i]` |
| precondition not satisfied, `failed precondition` under a `forall` over a predicate | the closures you passed do not make the lemma's hypothesis true | pass closures for which it holds (W1's probe) |
| Could not automatically infer triggers for this quantifier | a `forall\|x: int\| p(x)` has no term Verus can use as a trigger | quantify over positions `i` of `s`, so `s[i]` is the trigger |
| error[E0282]: type annotations needed (on a closure `\|x\| …`) | a spec closure needs its parameter type | write `\|x: int\| …` |

In the ✔/✘ tree a closure argument prints as `(|x| x > old(k))`, with `old(k)` the parameter `k`
as passed in. In a failed precondition the closures are already applied and show as `tmp%(y)`:
read the tree off the source line of the call instead.

---

## Part 1 · `all`

Statement: `all(s, p)` holds when `p(s[i])` holds at every position `0 <= i < s.len()` of `s`. The
frozen lemmas pin it down: `all_intro` gives `all(s, p)` when `p(s[i])` holds at every position,
and `all_elim` gets `p(s[i])` back out of `all(s, p)`. `all_weaken` replaces `p` by any `q` with
`p(x) ==> q(x)` for every `x`, and `all_above` says that when every element is `> k`, every element is `>= k`, with that predicate passed as the closure `|x: int| x >= k`.

### Predicates as arguments

**R1 · `spec_fn(int) -> bool` parameters and closure arguments** change the **context**. A
parameter `p: spec_fn(int) -> bool` is a mathematical function from `int` to `bool`; inside the
body you apply it like a spec fn, `p(x)`. A closure `|x: int| x > k` is such a function, and it may
use variables of the surrounding code (here `k`). Applied to a value it is its body with the value
put in for `x`, and the verifier knows that by itself. A lemma stated for every `f`
(`count_le_len`) gives its fact for a closure when called with that closure as the argument: nothing
about the closure is known otherwise. Two closures that look different, `|x: int| x > k` and
`|x: int| k < x`, are different terms: the verifier proves them equal when asked, but does not
substitute one for the other inside `count(…)` on its own. Placeholders: `count(s, f)`, the number
of elements of `s` that satisfy `f`, defined recursively; `k: int`.

| Experiment | Verifier |
|---|---|
| probe `assert((\|x: int\| x > k)(k + 1));` | ✓ known |
| probe `assert(count(s, \|x: int\| x > k) <= s.len());` | ✗ unknown |
| off R1 `count_le_len(s, \|x: int\| x > k);` | ✗ postcondition `count(s, \|x: int\| x > k) <= s.len(),` |
| probe `assert(count(s, \|x: int\| k < x) <= s.len());` | ✗ unknown |
| probe `assert((\|x: int\| k < x) == (\|x: int\| x > k));` | ✓ known |

The second probe sits above the step, so the lemma's fact is not known yet. The fourth sits below
it and still fails: the step gave the fact for `|x: int| x > k`, not for the other spelling.

### Worked combinations

**W1 · R1 + a quantified hypothesis over predicates:** `count_mono(s, f, g)` requires
`forall|y: int| f(y) ==> g(y)`. Called with `|x: int| x > 5` and `|x: int| x > 0`, the requirement
becomes `forall|y: int| y > 5 ==> y > 0`, which the verifier proves by itself; with the closures
swapped it is false and the call is rejected. `all_weaken` in the exercise has this hypothesis.
Placeholders: `count`, `count_mono`.

| Experiment | Verifier |
|---|---|
| probe `count_mono(s, \|x: int\| x > 0, \|x: int\| x > 5);` | ✗ precondition `count_mono(s, \|x: int\| x > 0, \|x: int\| x > 5);` |
| off W1 `count_mono(s, \|x: int\| x > 5, \|x: int\| x > 0);` | ✗ postcondition `count(s, \|x: int\| x > 5) <= count(s, \|x: int\| x > 0),` |

The exercise needs only R1: the body of `all` applies `p` inside a `forall`, and the four lemmas
then verify with their empty bodies.

## Traps

- **Do not write `#[trigger]` on the application `p(s[i])`.** The body means the same thing, but
  `all_weaken` then fails ("postcondition not satisfied"): its goal mentions `q(s[i])`, never
  `p(s[i])`, so the forall over `p` is never used. Without an annotation Verus picks `s[i]` (as
  does `p(#[trigger] s[i])`), and all four lemmas verify.
- **Quantify over positions, not values.** `forall|x: int| p(x)` has no trigger (an error), and
  with `#[trigger] p(x)` it means "p holds everywhere": `all_intro`, `all_weaken` and `all_above` fail.
- **Keep the guard.** Without `0 <= i < s.len()` the forall also speaks about `s[i]` outside `s`,
  whose value is unknown, and `all_intro` and `all_above` fail.
- **Closure parameters need a type:** `|x| x >= k` is a type error (E0282); write `|x: int| x >= k`.
- **The lemmas' empty bodies are frozen**, inside the spec region: if one fails, change `all`, not
  the lemma.
- **The checker does not make you write a closure.** The exercise's closure is in the frozen
  `all_above`; writing your own and passing it to a lemma is R1's experiment.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a predicate parameter | `p: spec_fn(int) -> bool` | R1 |
| apply it | `p(x)` | R1 |
| a predicate as an argument | `\|x: int\| x > k` (type the parameter; may use `k` from the context) | R1 |
| the trigger of a forall over positions `i` of `s` | `s[i]` (Verus picks it; no `#[trigger]` on `p(…)`) | R1 |
| a lemma for every predicate, at one closure | call it with the closure: `count_le_len(s, \|x: int\| x > k);` | R1 |
| the same closure, spelled differently | `assert((\|x: int\| k < x) == (\|x: int\| x > k));` | R1 |
| a hypothesis "p implies q everywhere" | `forall\|x: int\| #[trigger] p(x) ==> q(x)`; closures make it plain arithmetic | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
