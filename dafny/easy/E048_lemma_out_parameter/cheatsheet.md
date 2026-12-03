# E048 · Lemma that returns its witness: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with out-parameters, `requires`/`ensures`, lemmas and lemma calls
`L(x);`, and `exists` proved with a witness `assert P(t);` (E016, E042). `n % 3` is the remainder and
`n / 3` the quotient (rounded down) of `n` divided by 3. **New here:** a lemma with an out-parameter
(`lemma L(..) returns (k: T)`) and binding its result at the call (`var k := L(..);`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E048` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma, the context does not imply that `ensures` | assign the out-parameter (R1); for an `exists`, bring a witness into the context (R2) |
| out-parameter 'k', which is subject to definite-assignment rules, might be uninitialized at this return point | the lemma never assigns its out-parameter: lemmas follow the same rule as methods | assign `k` on every path |
| the method returns 1 value but is assigned to 0 variable (all return values must be assigned) | a lemma with an out-parameter was called as a statement `L(x);` (a resolution error: nothing is verified) | bind the result: `var k := L(x);` |
| ghost variables such as k are allowed only in specification contexts | in a method, `var k := L(x);` makes `k` ghost (a lemma's result is ghost), and compiled code used it | use `k` only in `assert`s, invariants and other lemma calls |
| expression is not allowed to invoke a lemma / lemma call is not allowed to be used in an expression context | a lemma with an out-parameter was called inside a function body | call it from a lemma or method; inside a function only `L(x); e` (no result) is allowed |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Third`

Statement: for `n` divisible by 3, return `k` with `n == 3 * k`. A lemma with an out-parameter is
proved like a method that computes it.

### A lemma with an out-parameter

**R1 · `lemma L(x: X) returns (r: T)` and `r := e;`** Inside the lemma the out-parameter works as in
a method: an assignment `r := e;` changes the **context** (afterwards `r == e`), and the `ensures`,
which speak about the final `r`, are the **goal list**. The out-parameter is ghost, like everything
in a lemma, so `e` may use ghost functions and any `int`. Placeholders: `a b: int` with
`a + 1 < b`, the result `m`, the guide's predicate `Between(a, m, b)` (`a < m < b`).

| Experiment | Verifier |
|---|---|
| probe `assert a < m;` | ✗ unknown |
| off R1 `m := m + 1;` | ✗ postcondition `ensures Between(a, m, b)` |
| probe `assert m == a + 1;` | ✓ known |

The guide first sets `m := a;` so that the step can be toggled alone; without any assignment the
verifier also reports the out-parameter as uninitialized (as the exercise's checkpoint shows).

## Part 2 · `MultipleOfThree`

Statement: for `n` divisible by 3, there is a `j` with `n == 3 * j`. The proof is one call to Third.

### Binding a lemma's result

**R2 · `var r := L(e);`** changes the **context**. `L`'s `requires` at `e` become a goal at the call,
and `L`'s `ensures` at `e` and `r` become known, with `r` a new name for the value `L` returned. The
caller sees only the `ensures`, never the body: R1's body sets `m` to `a + 1`, but after the call
the verifier knows only `Between(a, r, b)`. That known fact is a term of the shape the `exists` needs
(its trigger, `Between(a, _, b)`), so `r` becomes the witness without any further line. This is the
other half of E042: `var j :| P(j);` *takes* a witness from a known `exists`; a lemma that returns
one *gives* it. Placeholders: `a b: int` with `a + 1 < b`, the goal `exists m :: Between(a, m, b)`.

| Experiment | Verifier |
|---|---|
| probe `assert exists m :: Between(a, m, b);` | ✗ unknown |
| off R2 `var r := R1_mid(a, b);` | ✗ postcondition `ensures exists m :: Between(a, m, b)` |
| probe `assert Between(a, r, b);` | ✓ known |
| probe `assert r == a + 1;` | ✗ unknown |

### Worked combinations

**W1 · R1 + R2:** two out-parameters, `returns (m1: int, m2: int)`. A lemma call may assign an
out-parameter directly, `m1 := R1_mid(a, b - 1);`, so one lemma's result becomes part of another's.
The guide starts with `m1, m2 := a, b;` so each step can be toggled alone.

| Experiment | Verifier |
|---|---|
| off W1 `m1 := R1_mid(a, b - 1);` | ✗ postcondition `ensures Between(a, m1, m2) && Between(m1, m2, b)` |
| probe `assert m1 < b - 1;` | ✓ known |
| off W1 `m2 := m1 + 1;` | ✗ postcondition `ensures Between(a, m1, m2) && Between(m1, m2, b)` |

**W2 · R2 with two results:** `var p, q := W1_two(a, b);` binds both results, in order. Now the
context has `Between(a, p, q)` and `Between(p, q, b)`, but neither has the shape `Between(a, _, b)`,
so the `exists` is not proved by the call alone: a witness assert names one. Either `p` or `q`
works. The binding line itself is not a toggle (without it `p` and `q` do not exist and the file does
not resolve).

| Experiment | Verifier |
|---|---|
| probe `assert q == p + 1;` | ✗ unknown |
| probe `assert Between(a, p, b);` | ✓ known |
| off W2 `assert Between(a, q, b);` | ✗ postcondition `ensures exists m :: Between(a, m, b)` |

The exercise is R1 then R2: Third assigns its `k`, and MultipleOfThree binds Third's result. As in
R2 (not W2), the bound fact `n == 3 * k` already has the shape `n == 3 * _` that the `exists` needs,
so no witness assert is required.

## Traps

- **The checker cannot force the call.** MultipleOfThree also verifies with a direct witness
  assert, `assert n == 3 * (n / 3);`, without calling Third. That route works here only because the
  witness is a simple formula; the point of the exercise (and of topics 05, 06 and 18) is that a
  lemma can *compute* a witness once and hand it to every caller. Use the call.
- **A lemma with an out-parameter cannot be called as a bare statement.** `Third(n);` is a
  resolution error ("the method returns 1 value but is assigned to 0 variable"). Bind the result
  even if you never mention its name again.
- **Every path must assign the out-parameter**, in a lemma as in a method; otherwise
  "out-parameter 'k' … might be uninitialized at this return point".
- **The caller sees only the `ensures`.** R2's probe `assert r == a + 1;` fails even though R1's
  body sets exactly that. Put everything a caller needs into the `ensures`.
- **In a method, the bound name is ghost.** `var k := Third(n);` inside a method makes `k` ghost:
  using it in compiled code (`r := 3 * k;`) is a resolution error. Inside a function body a lemma with
  a result cannot be called at all.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma that returns a value | `lemma L(x: int) returns (r: int) requires … ensures P(x, r)` | R1 |
| set the result inside it | `r := e;` (on every path) | R1 |
| use the result in a caller | `var r := L(e);` then `P(e, r)` is known | R2 |
| prove `exists j :: P(j)` from a returned witness | `var r := L(e);` when `L` ensures `P(r)`; else add `assert P(r);` | R2, W2 |
| several results | `returns (m1: int, m2: int)`, `var p, q := L(e);` | W1, W2 |
| assign a result straight to an out-parameter | `m1 := L(e);` | W1 |
| take (not give) a witness of a known `exists` | `var j :\| P(j);` (E042) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
