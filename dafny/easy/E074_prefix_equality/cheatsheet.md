# E074 · Increment equals shift, up to depth k: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** lemmas with `requires`/`ensures`, a lemma that calls itself (induction), `decreases`
and the default measure of a lemma (its parameters in order, E052), `forall` statements, and
codatatypes with corecursive functions (E073): `codatatype Str = SCons(hd: int, tl: Str)` is a type
of infinite lists, and a function such as `Step(n, d) = SCons(n, Step(n + d, d))` builds one lazily.
`{:induction false}` turns off Dafny's own automatic induction, so the recursive call has to be
written. **New here:** prefix equality `s ==#[k] t` on a codatatype, for `k: nat`, and why plain
`s == t` needs it.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a whole call or lemma lists its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E074` checks that. A failure about a
codatatype also points at the `codatatype` line ("this proposition could not be proved"); the rows
list the clause that matters.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and the `codatatype` line) | the `==#[k]` (or `==`) in the `ensures` does not follow from what is known | for `==#[k]`: the tails' prefix equality at depth `k - 1`, from a recursive call (W1); for `==`: every depth at once (W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| cannot prove termination; try supplying a decreases clause | no `decreases` clause, and the default measure (the parameters in order) does not go down at this call | `decreases k`, the parameter that goes down (W1) |
| decreases expression at index 0 must be bounded below by 0 | comes with the previous one: the default measure starts with an `int` parameter, which may be negative | the same: `decreases k` |
| decreases clause might not decrease | the `decreases` you wrote does not go down at this call | call at `k - 1`, not at `k` |
| value does not satisfy the subset constraints of 'nat' | an argument `k - 1` is passed where `k: nat` is expected, on a path where `k` may be 0 | guard the call with `if k > 0` |

---

## Part 1 · `IncFromK`

Statement: `From(n)` is the stream `n, n + 1, n + 2, …` and `Inc(s)` adds 1 to every element of
`s`. Prove that `Inc(From(n))` and `From(n + 1)` agree on their first `k` elements, for every
`k: nat`. The lemma carries `{:induction false}`; the termination measure goes on its own line
between `// END SPEC` and the body.

### Prefix equality

**R1 · `s ==#[k] t`** (prefix equality, `k: nat`) changes the **goal**: it says that the first `k`
elements of `s` and `t` agree. The verifier knows its definition one level at a time:
`s ==#[0] t` always holds, and for `k > 0`, `s ==#[k] t` means `s.hd == t.hd && s.tl ==#[k - 1] t.tl`.
A deeper prefix gives every shallower one. Plain `s == t` on a codatatype means `s ==#[k] t` for
**every** `k`, so no finite unfolding reaches it. On a concrete stream the verifier unfolds a depth
of 2 by itself, but not 3; for a depth `k` it does not know, the step from `k` to `k - 1` comes from
induction on `k` (W1). Placeholders: streams `s t: Str` with head `hd` and tail `tl`, `k: nat` with
`k > 0`; for the concrete depths, `Dbl(Step(n, 1))` and `Step(2 * n, 2)`, both `2n, 2n + 2, …`.

| Experiment | Verifier |
|---|---|
| off R1 `requires s.hd == t.hd` | ✗ postcondition `ensures s ==#[k] t` |
| off R1 `requires s.tl ==#[k - 1] t.tl` | ✗ postcondition `ensures s ==#[k] t` |
| probe `assert s ==#[0] t;` | ✓ known |
| probe `assert s ==#[k - 1] t;` | ✓ known |
| probe `assert s == t;` | ✗ unknown |
| probe `assert Dbl(Step(n, 1)) ==#[2] Step(2 * n, 2);` | ✓ known |
| probe `assert Dbl(Step(n, 1)) ==#[3] Step(2 * n, 2);` | ✗ unknown |
| probe `assert Dbl(Step(n, 1)) == Step(2 * n, 2);` | ✗ unknown |

Both `requires` are needed: equal heads alone, or equal tails alone, say nothing about the first
`k` elements. The last probe is the reason `==#[k]` exists: full equality of two infinite streams
is out of reach of unfolding, and prefix equality at a variable depth is what induction can prove.

### Worked combinations

**W1 · R1 + induction on k:** prove `Dbl(Step(n, 1)) ==#[k] Step(2 * n, 2)` for every `k`. At
`k > 0`, R1 splits the goal into equal heads (automatic: both are `2 * n`) and the tails' prefix
equality at depth `k - 1`. The tails are `Dbl(Step(n + 1, 1))` and `Step(2 * (n + 1), 2)`, so that
is the lemma itself at `n + 1` and `k - 1`. The call moves `n` up; with no clause the measure is
`n, k` (the parameters in order), which fails, so the lemma says `decreases k`.
`{:induction false}` stops Dafny's own induction, which proves this lemma by itself (the
`W1_auto` probe), so the call is needed.

| Experiment | Verifier |
|---|---|
| off W1 `decreases k` | ✗ termination `W1_dbl(n + 1, k - 1);` |
| probe `assert Dbl(Step(n, 1)).tl == Dbl(Step(n + 1, 1));` | ✓ known |
| probe `assert Step(2 * n, 2).tl == Step(2 * (n + 1), 2);` | ✓ known |
| probe `assert Dbl(Step(n, 1)).tl ==#[k - 1] Step(2 * n, 2).tl;` | ✗ unknown |
| off W1 `W1_dbl(n + 1, k - 1);` | ✗ postcondition `ensures Dbl(Step(n, 1)) ==#[k] Step(2 * n, 2)` |
| probe `W1_dbl(n + 1, k);` | ✗ termination `W1_dbl(n + 1, k);` |
| probe `lemma W1_auto(n: int, k: nat) ensures Dbl(Step(n, 1)) ==#[k] Step(2 * n, 2) decreases k { }` | ✓ known |

Without `decreases k` there are two termination errors at the call: "cannot prove termination" and
"decreases expression at index 0 must be bounded below by 0" (index 0 is `n`, an `int`). The third
probe is the gap the call closes: before it, the tails' prefix equality is unknown.

**W2 · R1 + W1:** from every depth to plain equality. A `forall` statement collects W1 at every
`k: nat`, and prefix equality at every depth is equality, so `Dbl(Step(n, 1)) == Step(2 * n, 2)`
follows. A `greatest lemma` (E075) proves the same equality with the same call shape and no
visible `k`: its hidden depth plays `k`'s role, and its recursive call needs no `decreases`.
Placeholders: as W1.

| Experiment | Verifier |
|---|---|
| off W2 `forall k: nat ensures Dbl(Step(n, 1)) ==#[k] Step(2 * n, 2) { W1_dbl(n, k); }` | ✗ postcondition `ensures Dbl(Step(n, 1)) == Step(2 * n, 2)` |
| probe `greatest lemma {:induction false} W2_co(n: int) ensures Dbl(Step(n, 1)) == Step(2 * n, 2) { W2_co(n + 1); }` | ✓ known |
| probe `greatest lemma {:induction false} W2_co(n: int) ensures Dbl(Step(n, 1)) == Step(2 * n, 2) { }` | ✗ postcondition `greatest lemma {:induction false} W2_co(n: int)` |

The exercise is W1 on other streams: the tails of `Inc(From(n))` and `From(n + 1)` are
`Inc(From(n + 1))` and `From(n + 2)`, the lemma itself at `n + 1`.

## Traps

- **`decreases k` is required.** A lemma's default measure is its parameters in order, here `n`
  first, and `n` goes up at the recursive call. The result is two errors at the call, "cannot prove
  termination; try supplying a decreases clause" and "decreases expression at index 0 must be
  bounded below by 0". The clause goes on its own line after `// END SPEC`, before the body.
- **Guard the call with `k > 0`.** At `k = 0` there is nothing to prove (`==#[0]` always holds), and
  `k - 1` is not a `nat` there: a call without the test is "value does not satisfy the subset
  constraints of 'nat'".
- **`{:induction false}` keeps the stub honest.** On the exercise itself Dafny's automatic induction
  happens not to succeed, but on lemmas of the same shape it does (W1's `W1_auto` probe), so the
  attribute makes sure the recursive call is yours.
- **The checker cannot force the induction on k.** A `greatest lemma` helper proving
  `Inc(From(n)) == From(n + 1)` (W2's probe shape), then called in `IncFromK`, also verifies: full
  equality gives every prefix. That route is E075's construct; this exercise's answer (H3) is the
  induction on `k`.
- **Plain `==` on streams is never proved by unfolding.** It means agreement at every depth, so it
  needs induction over all depths (W2's `forall`) or a `greatest lemma`.
- **Concrete depths are automatic only up to about 2.** `==#[2]` on concrete streams verifies by
  itself, `==#[3]` does not (R1): even a fixed depth may need the induction lemma.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "the first k elements agree" | `s ==#[k] t` with `k: nat` | R1 |
| what `==#[k]` means at `k > 0` | `s.hd == t.hd && s.tl ==#[k - 1] t.tl` (and `s ==#[0] t` always holds) | R1 |
| prove `==#[k]` for every `k` | a lemma with `decreases k` and `if k > 0 { L(…tails…, k - 1); }` | W1 |
| the measure when another parameter goes up | `decreases k` (the default is the parameters in order) | W1 |
| a lemma whose recursive call must be written | `lemma {:induction false} L(...)` | W1 |
| plain `==` from every depth | `forall k: nat ensures s ==#[k] t { L(…, k); }` | W2 |
| plain `==` without a visible depth | `greatest lemma` with the same recursive call (E075) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
