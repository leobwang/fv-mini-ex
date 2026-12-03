# E051 · Explicit trigger: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, `assert`, and `forall x :: P(x)` inside
a formula. A `ghost predicate` with no body (`ghost predicate Good(i: int)`) is an unknown
true/false property of `i`: the verifier knows nothing about it except what a `requires` says.
**New here:** triggers: `forall i {:trigger T(i)} :: P(i)`, and when the verifier uses a known
`forall` at a particular value.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E051` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma the context does not contain the `ensures` fact; here, the `forall` was never used at the value the `ensures` needs | mention a term that matches the trigger at that value (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it; for an instance of a `forall`, its trigger term (R1) |
| Could not find a trigger for this quantifier (a warning, which the checker treats as an error) | a `forall` you wrote has no term the verifier can use as a trigger (for example an arithmetic-only body such as `y + x == x + y`) | restate the fact without the quantifier, or put the body in a function and add `{:trigger F(…)}` on it (a trigger must be a function application that mentions every bound variable) |

---

## Part 1 · `UseIt`

Statement: the requires says `Good(i)` for every `int` `i`, with the trigger `Idx(i)`; prove
`Good(7)`. `Idx` is the identity function, so `Idx(7) == 7`.

### Using a forall at one value

**R1 · `forall k {:trigger T(k)} :: P(k)`** in the **context**. The verifier does not use a known
`forall` at every possible value. It uses it at a value `v` only when a term matching the trigger,
here `Tag(v)`, appears somewhere in the proof: in an `assert`, a call, an `ensures`, any
expression. Then `P(v)` joins the **context**. Mentioning the conclusion `Marked(3)` does not count,
because `Marked(3)` does not match `Tag(k)`. Each value needs its own term: `Tag(3)` gives
`Marked(3)` and nothing about `Marked(4)`. Without `{:trigger}`, Dafny picks a trigger itself; for
`forall k :: Marked(k)` it would pick `Marked(k)`, and the `ensures` alone would fire it. The
explicit trigger is what makes the term matter. Placeholders: `Tag(k) = k`, `Marked` a bodiless
ghost predicate, the requires `forall k {:trigger Tag(k)} :: Marked(k)`, the goal `Marked(3)`.

| Experiment | Verifier |
|---|---|
| probe `assert Marked(3);` | ✗ unknown |
| probe `assert Marked(Tag(3));` | ✓ known |
| off R1 `assert Tag(3) == 3;` | ✗ postcondition `ensures Marked(3)` |
| probe `assert Marked(4);` | ✗ unknown |

The first two probes differ only in the term `Tag(3)`: the second one carries the trigger term
itself, so it fires the `forall` and passes even before the step. The last probe shows that the
step fires the `forall` at `3` only.

### Worked combinations

**W1 · R1 twice:** a step rule `forall k {:trigger Next(k)} :: Marked(k) ==> Marked(Next(k))`
with `Next(k) = k + 1`, and `Marked(0)` known. Reaching `Marked(2)` takes two instances, at `k = 0`
and at `k = 1`, so both terms `Next(0)` and `Next(1)` must appear. Each instance is one link of the
chain.

| Experiment | Verifier |
|---|---|
| off W1 `assert Next(0) == 1;` | ✗ postcondition `ensures Marked(2)` |
| probe `assert Marked(1);` | ✓ known |
| probe `assert Marked(2);` | ✗ unknown |
| off W1 `assert Next(1) == 2;` | ✗ postcondition `ensures Marked(2)` |

After the first step only `Marked(1)` is known; `Marked(2)` waits for the term `Next(1)`. Without
the first step, the instance at `k = 1` still fires, but it needs `Marked(1)`, which nobody proved.

The exercise is R1 at one value: mention `Idx(7)`, and the requires gives `Good(7)`.

## Traps

- **Any statement that mentions the trigger term works.** `assert Idx(7) == 7;`,
  `assert Good(Idx(7));` and `var _ := Idx(7);` all verify; the checker cannot tell them apart.
  The point is the same in each: the term `Idx(7)` must appear.
- **Asserting the goal is not a trigger.** `assert Good(7);` fails with "assertion might not hold":
  `Good(7)` does not match `Idx(i)`.
- **The term must be at the right value.** `assert Idx(3) == 3;` fires the requires at `3` and
  leaves the postcondition `Good(7)` unproved.
- **A bodiless ghost predicate is legal** and gives no warning; it simply has no definition to
  unfold. A bodiless *lemma* is different: its `ensures` gets the warning "This ensures clause is
  part of a bodyless method", which the checker rejects.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Here the fact was one instance away: look for the missing trigger term.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `forall` with a chosen trigger | `forall i {:trigger T(i)} :: P(i)` (`T(i)` mentions every bound variable) | R1 |
| use a known `forall` at the value `v` | mention `T(v)` in any statement, e.g. `assert T(v) == …;` | R1 |
| use it at several values | one term per value: `T(v1)`, `T(v2)`, … | W1 |
| chain a step rule `P(k) ==> P(Next(k))` | mention `Next(0)`, `Next(1)`, … in order | W1 |
| a property with no definition | `ghost predicate Good(i: int)` (no body) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
