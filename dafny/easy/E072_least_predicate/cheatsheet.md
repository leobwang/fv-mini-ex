# E072 · Even by rules: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** predicates, lemmas with `requires`/`ensures`, a lemma that calls itself on a smaller
argument (induction), `%`, and that `{:induction false}` turns off Dafny's own automatic induction
so the recursive call has to be written. **New here:** a predicate defined by rules (`least
predicate`), and a lemma by induction on how such a predicate was derived (`least lemma`), with its
hidden depth `_k` and the prefix predicate `P#[_k]`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a whole statement lists its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E072` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on some path the context does not give the `ensures`; in a least lemma, usually the case of the recursive rule | call the lemma on what that rule used (R1) |
| a precondition for this call could not be proved (+ related locations: the `requires`, and the predicate's body) | the callee's `requires` is not known at the call. In a least lemma, a recursive call needs a derivation one step shorter, `P#[_k - 1] (m)`; the current argument does not have one | call on the argument the last rule used, not on `n` itself (R1) |
| value does not satisfy the subset constraints of 'nat' | an argument such as `n - 2` may be negative where a `nat` is expected | make the call only in the case where it is at least 0 (here: `n != 0`, which with `Ev(n)` gives `n >= 2`) |
| decreases expression must be bounded below by 0 (+ related location: the lemma's parameter) | an ordinary lemma recurses on an `int`, its default measure, which can go below 0 | use a least lemma, whose calls go down in the hidden depth `_k` (W1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `EvIsEven`

Statement: `Ev` is defined by two rules: `0` is `Ev`; if `n - 2` is `Ev` (and `n >= 2`, so that
`n - 2` is a `nat`), so is `n`. `least predicate` means: `Ev(n)` holds exactly when `n` is reached by
finitely many uses of the rules (a **derivation**). Prove that every `Ev` number is even,
`n % 2 == 0`. The lemma is a `least lemma` with `{:induction false}`: without that attribute Dafny
proves it on its own by an automatic induction, and the stub would already pass.

### Induction on a derivation

**R1 · `least predicate` + `least lemma L(n) requires P(n) ensures Q(n)`** changes the **context**
and the **goal list**. A `least predicate P(x) { body }` is true exactly where finitely many uses of
its rules reach `x`. A `least lemma` whose `requires` is `P(n)` is an induction on that derivation.
Dafny gives the lemma a hidden depth `_k` (of type `ORDINAL`; read it as a natural number). Inside
the body the `requires` is known as the **prefix predicate** `P#[_k] (n)`: "`P(n)` has a derivation of
depth at most `_k`". It unfolds one rule, with depth `_k - 1` for the smaller case. A recursive call
`L(m)` is a call at depth `_k - 1`: its `requires` is `P#[_k - 1] (m)`, so you may call the lemma
exactly on what the last rule used, and no `decreases` clause is needed. Placeholders: the guide's
`least predicate Hop(n: int) { n == 1 || Hop(n - 3) }` (1, 4, 7, …: a frog that starts on square 1
and jumps 3 forward) and the claim `n % 3 == 1`.
(This page writes a space in `P#[_k] (n)`; Dafny accepts it with or without the space.)

| Experiment | Verifier |
|---|---|
| probe `assert Hop#[_k] (n);` | ✓ known |
| probe `assert Hop#[_k - 1] (n - 3);` | ✓ known |
| off R1 `R1_hop(n - 3);` | ✗ postcondition `ensures n % 3 == 1` |
| probe `R1_hop(n);` | ✗ precondition `requires Hop(n)` |

The two known probes are the prefix predicate at work: at the top of the body the derivation has
depth `_k`; in the `n != 1` case the second rule was used, so `n - 3` has a derivation of depth
`_k - 1`. The last probe calls the lemma on `n` itself: that needs `Hop#[_k - 1] (n)`, which is not
known, so a least lemma cannot loop on its own argument. The error is reported twice, once for each
side of the predicate's `||`.

### Worked combinations

**W1 · R1 from an ordinary lemma:** outside a least lemma, `Hop(n)` means the whole predicate, and
the call `R1_hop(n)` needs exactly that. Recursion on `n` itself fails here: `n` is an `int`, an
ordinary lemma's default measure is its parameter, and `n - 3` is not bounded below. The hidden
depth `_k` is what makes R1's call terminate.

| Experiment | Verifier |
|---|---|
| off W1 `R1_hop(n);` | ✗ postcondition `ensures n % 3 == 1` |
| probe `if n != 1 { W1_plain(n - 3); }` | ✗ termination `if n != 1 { W1_plain(n - 3); }` |

**W2 · R1 to rule a value out:** a least predicate is false wherever no derivation exists, but the
verifier cannot see that by unfolding: `Hop(0)` unfolds to `Hop(-3)`, then `Hop(-6)`, and never
stops. Assume `Hop(3 * k)` and call the least lemma: its `ensures` says `(3 * k) % 3 == 1`, a
contradiction, so `Hop(3 * k)` is false.

| Experiment | Verifier |
|---|---|
| probe `assert !Hop(3 * k);` | ✗ unknown |
| off W2 `R1_hop(3 * k);` | ✗ postcondition `ensures !Hop(3 * k)` |

The exercise is R1 on `Ev`: split on which rule derived `Ev(n)`, and in the second rule's case
call `EvIsEven` on the number that rule used.

## Traps

- **`{:induction false}` is why the stub fails.** Without it, Dafny proves `EvIsEven` by an
  automatic induction of its own, and the empty body verifies. With it, you write the recursive
  call.
- **The checker cannot force induction on the derivation.** `Ev`'s argument is a `nat`, so the same
  call `EvIsEven(n - 2)` is also a valid ordinary induction on `n`: `n - 2 < n` and stays at least 0.
  The frozen `least lemma` makes it an induction on the derivation, but you write the same line
  either way. The difference shows on an `int` (W1): there only the least lemma's hidden depth
  makes the recursion terminate.
- **Call on what the rule used, not on `n`.** `EvIsEven(n)` inside the body is "a precondition for
  this call could not be proved", not a termination error: the call needs a shorter derivation of
  `n`, and there is none.
- **The guard `n >= 2` is in the definition because `Ev` takes a `nat`.** In the lemma, `n != 0`
  together with `Ev(n)` gives `n >= 2`, so `n - 2` is a `nat`. A call without the split is "value does
  not satisfy the subset constraints of 'nat'".
- **Concrete members are automatic for small numbers, non-members never are.** The verifier unfolds
  `Ev(4)` or `Hop(4)` by itself (a few rule steps), but it cannot unfold its way to `!Hop(0)`: that
  needs a least lemma (W2).
- **Inside a least lemma, the `requires` is the prefix predicate `P#[_k] (n)`**, not `P(n)`. Probing
  with `P#[_k]` and `P#[_k - 1]` (R1) shows what the verifier knows; `_k` exists only inside a least
  lemma.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a predicate defined by rules | `least predicate P(n: int) { base \|\| P(smaller) }` | R1 |
| induction on how `P(n)` was derived | `least lemma {:induction false} L(n: int) requires P(n) ensures Q(n)` | R1 |
| the induction hypothesis | in the case of the recursive rule, call `L(m)` on what the rule used | R1 |
| see the derivation depth | probe `assert P#[_k] (n);` / `assert P#[_k - 1] (m);` | R1 |
| why a least lemma's call needs no `decreases` | it is a call at depth `_k - 1` | R1, W1 |
| use the least lemma elsewhere | `L(n);` where `P(n)` is known | W1 |
| prove `!P(x)` | `if P(x) { L(x); }` with `Q(x)` false | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
