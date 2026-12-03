# M033 · Map and filter: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions, generic parameters
`<T>`, sequences, concatenation `a + b` and slices `s[1..]`. **New here:** function-typed
parameters (`p: T -> bool`, applied as `p(x)`), sequence comprehensions with a `requires` in the
lambda, induction by a recursive lemma call under `{:induction false}`, and the two
extensionality asserts that let a front-recursive function see through a concatenation.

A **function-typed parameter** `f: T -> U` is any total function from `T` to `U`; `f(x)` applies
it. The verifier knows nothing about `f` beyond its type, so `f(x)` and `p(x)` are unknown values
of type `U` and `bool`. The guide's `CountIf(p, s)` takes such a `p`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M033` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that branch, what the verifier knows does not imply that `ensures` | the missing fact: a recursive call (R2) or an extensionality assert (R3, R4) on that branch |
| index out of range | `s[e]` with `e` not known to be in `0 .. \|s\| - 1`; inside a lambda only the lambda's own `requires` is known | a `requires` on the lambda (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `MapSeq`

Statement: `MapSeq(f, s)` has the length of `s`, and its element `i` is `f(s[i])`.

**R1 · `seq(n, i requires 0 <= i < n => e)`** changes the **context**: it is the sequence of length
`n` whose element `i` is `e`, and the verifier knows both facts afterwards (`|r| == n`, and
`r[i] == e` for every `i` in range). The lambda `i => e` is checked on its own, for every `int` `i`:
when `e` indexes a sequence, the lambda's `requires` is the only thing that tells the verifier `i`
is in range. Placeholders: `s: seq<int>`, the element rule `e = s[|s| - 1 - i]` (the reverse of `s`).

| Experiment | Verifier |
|---|---|
| off R1 `requires 0 <= i < \|s\|` | ✗ index `=> s[\|s\| - 1 - i]);` |
| probe `assert \|r\| == \|s\|;` | ✓ known |
| probe `assert forall i :: 0 <= i < \|s\| ==> r[i] == s[\|s\| - 1 - i];` | ✓ known |

The two probes are the point: the comprehension's ensures-style facts come for free, so a function
whose body is a comprehension usually proves its `ensures` with no extra step.

## Part 2 · `FilterSound`

Statement: every element of `Filter(p, s)` is an element of `s` and satisfies `p`.

**R2 · a lemma that calls itself on a smaller argument** changes the **context**: the call
`R2_induction(p, s[1..]);` puts the lemma's own `ensures` at `s[1..]` into the context, the
induction hypothesis. The verifier checks that the argument is smaller (`|s[1..]| < |s|`), so the
recursion is a proof by induction. `{:induction false}` turns off Dafny's automatic induction,
which would otherwise supply this call by itself (the exercise's lemmas carry it, so you must write
the call). Placeholders: `p: int -> bool`, `s: seq<int>`, the guide's `CountIf`.

| Experiment | Verifier |
|---|---|
| probe `assert CountIf(p, s) == (if p(s[0]) then 1 else 0) + CountIf(p, s[1..]);` | ✓ known |
| probe `assert CountIf(p, s[1..]) <= \|s[1..]\|;` | ✗ unknown |
| off R2 `R2_induction(p, s[1..]);` | ✗ postcondition `ensures CountIf(p, s) <= \|s\|` |

The first probe: the verifier unfolds a recursive function one step by itself. The second: it does
not know the statement for the tail until the recursive call.

**W1 · R2 on a "for every element" ensures:** every element of `Cap(hi, s)` (s with elements above
`hi` replaced by `hi`) is in `s` or equals `hi`, and is at most `hi`. Membership in a concatenation
and "in `s[1..]` implies in `s`" are known by themselves; the induction hypothesis for the tail is
the one missing fact.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: x in s[1..] ==> x in s;` | ✓ known |
| probe `assert forall x :: x in Cap(hi, s[1..]) ==> (x in s[1..] \|\| x == hi) && x <= hi;` | ✗ unknown |
| off W1 `W1_cap(hi, s[1..]);` | ✗ postcondition `ensures forall x :: x in Cap(hi, s) ==> (x in s \|\| x == hi) && x <= hi` |

## Part 3 · `FilterConcat`

Statement: filtering a concatenation is the concatenation of the filtered pieces.

**R3 · `assert (s + t)[1..] == s[1..] + t;`** changes the **context**. A front-recursive function
(`CountIf` in the guide, `Filter` in the exercise) on `s + t` unfolds by itself to a step on the
first element and a recursive part on `(s + t)[1..]`. The verifier does not see that
`(s + t)[1..]` is `s[1..] + t`. The assert makes it compare the two sequences element by element
(extensionality); afterwards the two are the same term, so a fact about one is a fact about the
other. Placeholders: `p: int -> bool`, `s t: seq<int>` with `|s| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + t)[0] == s[0];` | ✓ known |
| probe `assert CountIf(p, s + t) == (if p(s[0]) then 1 else 0) + CountIf(p, (s + t)[1..]);` | ✓ known |
| off R3 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures CountIf(p, s + t) == (if p(s[0]) then 1 else 0) + CountIf(p, s[1..] + t)` |

**R4 · `assert s + t == t;` (with `s` empty)** changes the **context**. Concatenating an empty
sequence changes nothing, but a function of `s + t` is a different term from the same function of
`t` until the verifier compares the two sequences (extensionality, as in R3). Placeholders:
`p: int -> bool`, `s t: seq<int>` with `|s| == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert \|s + t\| == \|t\|;` | ✓ known |
| off R4 `assert s + t == t;` | ✗ postcondition `ensures CountIf(p, s + t) == CountIf(p, t)` |

### Worked combination

**W2 · R2 + R3 + R4:** `Rep(x, n) + t` (n copies of `x`, then `t`) has `n` more elements
satisfying `p` than `t` if `p(x)`, else as many. Induction on `n` (R2). For `n > 0`, the tail of the
concatenation is `Rep(x, n - 1) + t` (R3's shape), then the induction hypothesis at `n - 1`. For
`n = 0`, the concatenation is just `t` (R4's shape).

| Experiment | Verifier |
|---|---|
| off W2 `assert (Rep(x, n) + t)[1..] == Rep(x, n - 1) + t;` | ✗ postcondition `ensures CountIf(p, Rep(x, n) + t) == (if p(x) then n else 0) + CountIf(p, t)` |
| off W2 `W2_rep(p, x, n - 1, t);` | ✗ postcondition `ensures CountIf(p, Rep(x, n) + t) == (if p(x) then n else 0) + CountIf(p, t)` |
| off W2 `assert Rep(x, n) + t == t;` | ✗ postcondition `ensures CountIf(p, Rep(x, n) + t) == (if p(x) then n else 0) + CountIf(p, t)` |

Each missing step is reported on its own branch: the error points at `if n > 0 {` for the first two
and at `} else {` for the third.

## Traps

- **`{:induction false}` on both spec lemmas.** With automatic induction on, Dafny would close
  `FilterSound`'s empty stub by itself, and would supply `FilterConcat`'s recursive call, but not
  its two extensionality asserts (R3, R4): those are needed either way. With it off, the
  induction hypothesis is only there if you write the recursive call (R2).
- **The lambda in a comprehension is checked for every `int`.** `seq(|s|, i => s[i] + 1)` fails with
  "index out of range": the verifier does not use the length argument to bound `i`. Write
  `i requires 0 <= i < |s| =>` (R1).
- **Equal sequences are different terms until compared.** `Filter(p, (a + b)[1..])` and
  `Filter(p, a[1..] + b)` are not linked until `assert (a + b)[1..] == a[1..] + b;` (R3); the
  same holds for `a + b` and `b` when `a` is empty (R4). Without them the `ensures` is "could not be
  proved", even though it is true.
- **Each branch needs its own fact.** In an `if`/`else` proof the error names the branch that lacks
  a step: the `if` line for the then-branch, the `else` line for the other.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function as a parameter | `f: T -> U`, applied as `f(x)` | |
| a sequence of length n with element i = e | `seq(n, i requires 0 <= i < n => e)` | R1 |
| indexing inside the lambda | the lambda's `requires 0 <= i < n` | R1 |
| the induction hypothesis on the tail | `if \|s\| > 0 { L(s[1..]); }` in lemma `L` | R2 |
| "every element of F(s) is …" by induction | the same recursive call; membership in `[x] + t` is automatic | R2, W1 |
| see through the tail of a concatenation | `assert (a + b)[1..] == a[1..] + b;` | R3 |
| drop an empty left piece | `assert a + b == b;` when `\|a\| == 0` | R4 |
| distribute a front-recursive function over `+` | split on `\|a\| == 0`; R4 / R3 + recursive call on `a[1..]` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
