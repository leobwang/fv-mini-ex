# E054 · Split and rotate with a tuple: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and methods, `requires`/`ensures`, sequences, slices
`s[..k]` (the first `k` elements) and `s[k..]` (the rest), concatenation `s + t`, `nat`, `/` and
`%`. **New here:** tuple types `(A, B)`, tuple literals `(a, b)`, components `p.0` and `p.1`, and
destructuring `var (x, y) := e;` in statements and in expressions.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E054` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, at the conjunct that failed) | the value returned does not satisfy that part of the `ensures` | check which component goes where: names bind by position |
| out-parameter 't', which is subject to definite-assignment rules, might be uninitialized at this return point | the method never assigns `t` | assign `t` after destructuring |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| function precondition could not be proved | a call such as `SplitAt(s, k)` where `k <= \|s\|` is not known | the caller's own `requires` |
| (resolution) constructor _#Make3 does not exist in datatype _tuple#2 | `var (x, y, z) := p;` with `p` a pair: a pattern needs exactly as many names as the tuple has components (`_tuple#2` is Dafny's name for pairs) | one name per component; nothing verifies until this is fixed |
| (resolution) member '2' does not exist in datatype '_tuple#2' | `p.2` on a pair: components count from 0, so a pair has only `.0` and `.1` | `p.0` or `p.1` |

---

## Part 1 · `SplitAt`

Statement: `SplitAt(s, k)` returns the pair `(l, r)` with `l + r == s` and `|l| == k`: `l` is the
first `k` elements of `s`, `r` the rest. The body is one tuple literal.

### Tuples

**R1 · `(A, B)`, `(a, b)`, `p.0`, `var (x, y) := e;`** A tuple type `(A, B)` holds one value of
each type; `(a, b)` builds one, and `p.0`, `p.1` read its components. A function may return a
tuple, which is how one function gives two results. Destructuring names all components at once:
the statement `var (x, y) := e;` and the expression `var (x, y) := e; body` (used in an `ensures`
or an `assert`; the body runs as far right as possible, so `var (x, y) := e; P && Q` covers both
conjuncts). It changes the **context**: afterwards the verifier knows `x == e.0` and `y == e.1`.
The names bind **by position**: `var (d, q) := p;` makes `d` the first component, whatever the
names suggest. Placeholders: `n: nat`, the result `p: (nat, nat)`, with
`ensures var (q, d) := p; n == 10 * q + d && d < 10`.

| Experiment | Verifier |
|---|---|
| probe `assert p.0 == 0 && p.1 == n;` | ✓ known |
| probe `assert p.1 < 10;` | ✗ unknown |
| off R1 `p := (n / 10, n % 10);` | ✗ postcondition `ensures var (q, d) := p; n == 10 * q + d && d < 10` |
| probe `assert q == p.0 && d == p.1;` | ✓ known |
| probe `assert d < 10;` | ✓ known |
| probe `assert var (a, b) := p; a == n / 10;` | ✓ known |

Before the step `p` is `(0, n)`, so `n == 10 * q + d` holds but `d < 10` does not, and only that
conjunct is reported. After `var (q, d) := p;` the names are just the components; the last probe is
the expression form, with a name `b` that the body never uses (that is allowed).

## Part 2 · `Rotate`

Statement: `Rotate(s, k)` returns `s[k..] + s[..k]`, written with one call to `SplitAt` whose result
is destructured into two names.

### Worked combinations

**W1 · R1 with a call:** drop the last decimal digit of `n`, using the guide's
`DivMod10(n) = (n / 10, n % 10)`, whose `ensures` is `var (q, d) := DivMod10(n); n == 10 * q + d &&
d < 10`. After `var (q, d) := DivMod10(n);` the verifier knows that `ensures` written about `q` and
`d`, and that `DivMod10(n) == (q, d)`. The result `m` is the first component.

| Experiment | Verifier |
|---|---|
| probe `assert n == 10 * q + d && d < 10;` | ✓ known |
| probe `assert DivMod10(n) == (q, d);` | ✓ known |
| off W1 `m := q;` | ✗ postcondition `ensures 10 * m <= n < 10 * m + 10` |
| probe `m := d;` | ✗ postcondition `ensures 10 * m <= n < 10 * m + 10` · ✗ postcondition `ensures 10 * m <= n < 10 * m + 10` |

The last probe takes the wrong component: both halves of the chained comparison fail (for `n = 5`
the first, for `n = 100` the second).

`Rotate` does the same with `SplitAt(s, k)`: destructure the call (R1), then join the two parts in
the order the `ensures` asks for. `SplitAt`'s `ensures` is all the verifier needs about `l` and `r`.

## Traps

- **Names bind by position.** In `var (l, r) := SplitAt(s, k);`, `l` is the first component (the
  prefix). `var (r, l) := …` is legal and gives the postcondition error. So does `t := l + r;`:
  the `ensures` asks for the rest first, `s[k..] + s[..k]`.
- **The checker cannot force destructuring.** `t := s[k..] + s[..k];` without the call verifies,
  and so do `var p := SplitAt(s, k); t := p.1 + p.0;`. The exercise asks for `var (l, r) := …`
  because the topics write it everywhere (three components in topic 03: `var (a, f, b) := e;`);
  the guide's probes and H3 show it.
- **A destructuring `var` in an `ensures` extends to the end of the clause.** In
  `var (l, r) := SplitAt(s, k); l + r == s && |l| == k` both conjuncts see `l` and `r`. Wrap it in
  parentheses only if something after it must not see them.
- **The stub reports only one conjunct.** With `([], [])` the error points at `l + r == s` only:
  after a failure the verifier assumes that conjunct and goes on, and `[] + [] == s` gives `k == 0`.
- **Pattern errors are resolution errors.** `var (x, y, z) := p;` on a pair, or `p.2`, stops the
  whole file from verifying (see *Reading the verifier output* for the messages), so they cannot
  be probes in the guide.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a type holding two values | `(seq<int>, seq<int>)`, `(nat, nat)` | R1 |
| build a pair | `(a, b)` | R1 |
| read one component | `p.0`, `p.1` | R1 |
| name both components (statement) | `var (x, y) := e;` | R1 |
| name both components (expression, `ensures`/`assert`) | `var (x, y) := e; P(x, y)` | R1 |
| two results from one function | `function F(..): (A, B)`, body `(a, b)` | R1 |
| use a function's two results | `var (x, y) := F(..);` then `x`, `y`; F's `ensures` is known about them | W1 |
| compare whole pairs | `F(n) == (x, y)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
