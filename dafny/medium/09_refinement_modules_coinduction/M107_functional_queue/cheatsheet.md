# M107 · Functional queue: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, methods, `requires`/`ensures`, datatypes, sequences and slices
`s[1..]`. **New here:** a representation with an abstraction function (what a value *means*,
`Model`) and a data invariant (which values are well formed, `Valid`); the datatype update
`d.(f := v)`; case splits in a function body that restore the invariant; a lemma call inside a
function body.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M107` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the result of this branch of the function body does not satisfy that `ensures`; the related location points at the failing half (`Valid(…)` or the `Model(…) == …` equation) | a case split that handles this branch differently (R3), or a fact the body is missing (R2, R4) |
| Related location: this proposition could not be proved (inside a predicate's body) | the failing `ensures` calls a predicate, and this is the part of its body that does not hold, e.g. `q.back == []` in `Valid` | make the result satisfy that part: in this exercise, keep back empty whenever front is |
| index out of range | `s[i]` with `i` not known to be in `0 .. \|s\| - 1` | the invariant in `requires` (R2), or a length lemma called first (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Push`

Statement: the queue `q` is stored as two sequences, and its meaning is
`Model(q) = q.front + Rev(q.back)` (back holds the newest element first). `Valid(q)` says front is
empty only if the whole queue is. Push must keep `Valid` and mean `Model(q) + [x]`.

### Building the new value

**R1 · the datatype update `d.(f := v)`** changes the **context**: it is the value `d` with field
`f` replaced by `v`, so the verifier knows the result's `f` is `v` and every other field is `d`'s.
It is an expression, so in a function body it can be the result itself. Placeholders:
`m: Money` (fields `dollars`, `cents`).

| Experiment | Verifier |
|---|---|
| off R1 `r := r.(cents := 0);` | ✗ postcondition `ensures r.dollars == m.dollars && r.cents == 0` |
| probe `assert r.dollars == m.dollars;` | ✓ known |
| probe `assert r == m;` | ✗ unknown |

### Keeping the invariant

**R3 · a case split in a function body, `if c then e1 else e2`,** changes the **goal list**: the
`ensures` must hold for each branch, and each branch knows its guard (or its negation). The branch
you add is the case in which the plain answer would break the postcondition. In the exercise, the
plain answer is an update; the extra case is the one where that update would break `Valid`.
Placeholders: `x: int`, a bound `hi >= 0`.

| Experiment | Verifier |
|---|---|
| off R3 `if x < 0 then 0 else` | ✗ postcondition `ensures 0 <= R3_clamp(x, hi) <= hi` |
| off R3 `if x > hi then hi else` | ✗ postcondition `ensures 0 <= R3_clamp(x, hi) <= hi` |
| probe `assert 0 <= x <= hi;` | ✓ known |

The probe sits in the last branch: there the verifier knows both negated guards.

## Part 2 · `Peek`

Statement: return the head of a valid, non-empty queue, `Model(q)[0]`.

**R2 · a data invariant in the precondition, `requires Inv(x)`,** changes the **context**: inside
the body the verifier knows what `Inv` says about the fields. A fact about the meaning (here: the
items are non-empty) then becomes a fact about a field (the cached `n - 1` is an index). In the
exercise, `Valid(q)` and `Model(q) != []` together say `q.front != []`. Placeholders: `s: Sized`
(fields `items`, a cached length `n`), `SizedOk(s)` = `s.n == |s.items|`.

| Experiment | Verifier |
|---|---|
| off R2 `requires SizedOk(s)` | ✗ index `s.items[s.n - 1]` · ✗ postcondition `ensures R2_last(s) == s.items[\|s.items\| - 1]` |
| probe `assert s.n - 1 < \|s.items\|;` | ✓ known |

## Part 3 · `Pop`

Statement: remove the head of a valid, non-empty queue, keep `Valid`, and mean `Model(q)[1..]`.
It uses R3 and R1 again. When front would become empty, the rest of the queue moves over from
back.

### A lemma call inside a function body

**R4 · `L(a); e`** changes the **context** for `e`: `L`'s `ensures` at `a` are known while `e` is
checked. A function body cannot hold statements, but a lemma call followed by `;` and the result
expression is allowed (so is `assert P; e`). Use it when the body needs a fact that takes
induction, such as the length of a recursive function's result. This exercise needs no such
fact: Pop verifies without a length lemma for `Rev` (measured). R4 is here because a function
that does need one is the common case.
Placeholders: `s: seq<int>` with `|s| > 0`, `Twice(s)` doubling every element, the lemma
`TwiceLength(s)` with `ensures |Twice(s)| == |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Twice(s)\| == \|s\|;` | ✗ unknown |
| off R4 `TwiceLength(s);` | ✗ index `Twice(s)[\|s\| - 1]` |

The probe sits before the call: the length is unknown until the lemma has been called.

### Worked combinations

**W1 · R2 + R3 + R1:** subtract `c` cents (`0 <= c < 100`) from a normalized amount `m`, where
`Cents(m) = 100 * m.dollars + m.cents` is the meaning and `Norm(m)` = `0 <= m.cents < 100` the
invariant. The input's invariant bounds `m.cents` (R2). The plain answer, an update of `cents`
(R1), breaks `Norm` when `m.cents < c`, so that case borrows a dollar instead (R3). Pop has the same
shape: the plain answer drops front's head, and the case where front would become empty refills
it.

| Experiment | Verifier |
|---|---|
| off W1 `requires Norm(m)` | ✗ postcondition `Money(m.dollars - 1, m.cents - c + 100)` · ✗ postcondition `m.(cents := m.cents - c)` |
| off W1 `if m.cents < c then Money(m.dollars - 1, m.cents - c + 100) else` | ✗ postcondition `ensures Norm(W1_sub(m, c))` |
| probe `assert m.cents >= c;` | ✓ known |

Without the invariant, both branches fail: each is its own return path.

**W2 · R2 + R1 + R4:** double every element of a `Sized` and keep its cache right. The update
replaces `items` (R1) and keeps `n`, so `SizedOk` of the result needs `|Twice(items)| == n`: the
input's invariant gives `n == |items|` (R2), and the lemma call the length of `Twice` (R4).

| Experiment | Verifier |
|---|---|
| off W2 `requires SizedOk(s)` | ✗ postcondition `ensures SizedOk(W2_double(s))` |
| off W2 `TwiceLength(s.items);` | ✗ postcondition `ensures SizedOk(W2_double(s))` |

## Traps

- **Results must be `Valid` too, not only inputs.** Push on an empty queue must put `x` into front:
  an update of back alone fails with "a postcondition could not be proved on this return path",
  related location `q.back == []` in `Valid`. Pop's case where front has one element is the same
  trap.
- **Why `Valid` exists:** front is empty only if the whole queue is, so the head is always
  `q.front[0]` and Peek needs no reversal (constant time).
- **back holds the newest element first.** Push adds `x` at the newest end of back, the one `Rev`
  puts last; adding it at the other end, `q.back + [x]`, fails on the `Model` half of the
  postcondition.
- **This exercise needs no lemma.** `Model` is non-recursive and always unfolds; `Rev` unfolds one
  level on Push's new back by itself, which settles Push's `Model` half. Pop needs no length fact
  such as `|Rev(s)| == |s|` either. Where a body does need a fact that takes induction, it comes
  from a lemma (Dafny proves such a lemma with an empty body by automatic induction), called inline
  as in R4.
- **A function body is one expression.** Before the result it can hold a few statement-like
  forms, such as a lemma call or an `assert`, each followed by `;` and the rest of the expression.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a copy of a datatype value with one field changed | `d.(f := v)` | R1 |
| a fact the invariant gives about the fields | `requires Valid(q)`, then use the field directly | R2 |
| keep the invariant when the plain answer would break it | `if <bad case> then <repaired value> else <plain update>` | R3 |
| a lemma's fact inside a function body (not needed in this exercise) | `L(a); e` | R4 |
| a fact that needs induction (not needed in this exercise) | `lemma L(s: seq<int>) ensures … {}` (automatic induction), then call it | R4 |
| a result that is well formed and means the right thing | the plain update, plus one branch for each input where it would break the invariant | W1 |
| keep a cached field right after an update | the input's invariant (R2) plus a lemma about the new field (R4) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` (also `assert F; e` in a function) | |
