# E028 · Find with Option: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `ensures`, `if … then … else` expressions, recursion,
sequences and slices `s[1..]`, lemmas. **New here:** a generic datatype `Option<T>` with its
constructors, tests and field; `match` on an `Option` value with a bound name; sequence membership
`x in s` / `x !in s`; what a recursive function knows about its own recursive call.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E028` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the answer of the case it points to breaks that `ensures` | the case returns the wrong value (an unshifted index, `None` where `x` may be present), or a case is missing |
| destructor 'value' can only be applied to datatype values constructed by 'Some' | `o.value` is read where `o.Some?` is not known | test `o.Some?` first, or `match o` and use the bound name |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| missing case in match expression: None | no case fits that constructor (here: `case None` left out of the match) | add the case, or a final `case _` |

---

## Part 1 · `Find`

Statement: `Option<T>` is `None` or `Some(value)`. `Find(s, x)` returns `Some(i)` with `i` an index
of `s` and `s[i] == x`, or `None` when `x` occurs nowhere in `s` (`x !in s`).

### Building and reading an `Option`

**R1 · `Some(e)` / `None`, `o.Some?`, `o.val`** changes the **context**. A generic datatype
`datatype Opt<T> = None | Some(val: T)` declares one type for every `T`. After `r := Some(e)` the
verifier knows `r.Some?` (the test for that constructor) and `r.val == e` (the field). After
`r := None` it knows `r.None?`. Reading `r.val` is allowed only where `r.Some?` is known; otherwise
Dafny reports the destructor error. In the exercise the type is `Option`, the field `value`.
Placeholders: `n: int`, the result `r: Opt<int>` is `Some(n / 2)` when `n` is even.

| Experiment | Verifier |
|---|---|
| off R1 `r := Some(n / 2);` | ✗ postcondition `ensures n % 2 == 0 ==> r.Some?` |
| probe `assert r.Some? && r.val == n / 2;` | ✓ known |
| probe `assert r.None? ==> n % 2 != 0;` | ✓ known |
| probe `assert r.val == n / 2;` | ✗ unknown |

The last probe sits after the `if`, where `r` may still be `None`: Dafny says "destructor 'val' can
only be applied to datatype values constructed by 'Some'".

### Matching on an answer

**R2 · `match o case Some(v) => e1 case _ => e2`** changes the **context** of each case. In the case
`Some(v)` the verifier knows `o == Some(v)`, and `v` names the field (`v == o.val`), so no
destructor is needed. Cases are tried from the top; a later case knows that no case above fits, so
`case _` here knows `o == None`. Writing `case None => e2` instead of `case _` works the same.
Placeholders: `o: Opt<T>`, the default `d: T`.

| Experiment | Verifier |
|---|---|
| off R2 `case Some(v) => v` | ✗ postcondition `ensures o.Some? ==> R2_or(o, d) == o.val` |
| probe `assert o == None;` | ✓ known |

Without the step, every `o` reaches `case _` and the answer is `d`, even for `Some(v)`.

### Membership in a sequence

**R3 · `x !in s`** changes the **goal**: no index `i` of `s` has `s[i] == x` (`x in s` is the
opposite: some index has it). The verifier proves `x !in s` from the head and the tail, `s[0] != x`
and `x !in s[1..]`, but it does not know the tail fact by itself. In the guide, a lemma's recursive
call on `s[1..]` supplies it (the lemma has `{:induction false}`, so Dafny does not do that
induction for you). In the exercise, the recursive call `Find(s[1..], x)` supplies it through
`Find`'s own `ensures`. A probe also shows the index shift between `s[1..]` and `s`. Placeholders:
`Count(s, x)`, how often `x` occurs in `s`.

| Experiment | Verifier |
|---|---|
| probe `assert x !in s;` | ✗ unknown |
| off R3 `R3_absent(s[1..], x);` | ✗ postcondition `ensures x !in s` |
| probe `assert x !in s[1..];` | ✓ known |
| probe `assert s[0] != x;` | ✓ known |
| probe `assert forall i :: 0 <= i < \|s\| - 1 ==> s[1..][i] == s[i + 1];` | ✓ known |

The first probe sits before the call: the goal is not known yet. After the call, the tail fact and
the head fact are both known, and they give `x !in s`. The last probe is the shift: position `i` of
the tail is position `i + 1` of `s`.

### Worked combinations

**W1 · R1 + R2 on a recursive function:** `W1_max(s)`, the largest element of `s`, or `None` for an
empty `s`. It recurses on `s[1..]` and matches on the answer. Every call of `W1_max`, its own
recursive call included, knows the `ensures` of `W1_max` and little else (the verifier unfolds the
body only one level). So inside a match on a call's answer, the `ensures` are what is known about
it. The caller `W1_maxOr(s, d)` needs the third `ensures`.

| Experiment | Verifier |
|---|---|
| off W1 `ensures W1_max(s).Some? ==> forall k :: 0 <= k < \|s\| ==> s[k] <= W1_max(s).val` | ✗ postcondition `ensures forall k :: 0 <= k < \|s\| ==> s[k] <= W1_maxOr(s, d)` |
| probe `assert m in s[1..];` | ✓ known |
| probe `assert W1_max(s) == Some(m);` | ✓ known |
| probe `assert m in s;` | ✓ known |
| probe `assert \|s\| == 0;` | ✓ known |

The first probe is in `W1_max`'s case `Some(m)`: `m in s[1..]` is the second `ensures` of the
recursive call. The other three are in `W1_maxOr`: the case `Some(m)` knows the call's answer
and its `ensures`, the case `None` knows `|s| == 0` from the first `ensures`.

The exercise has W1's shape: recurse on `s[1..]`, match on the answer (R2), answer with `None` or
`Some` (R1). In case `None`, the call's `ensures` give `x !in s[1..]` (R3); in case `Some(i)`, they
give `s[1..][i] == x`, an index that is one off from an index of `s`.

## Traps

- **An index into `s[1..]` is not an index into `s`.** The recursive call's `Some(i)` means
  `s[1..][i] == x`, that is `s[i + 1] == x`. Returning `Some(i)` unshifted fails with "a
  postcondition could not be proved on this return path" at `Some(i)`, on `s[Find(s, x).value] == x`.
- **Check the head before recursing.** Without the `s[0] == x` case, the recursive call may answer
  `None` while `s[0] == x`, and `None` breaks `x !in s`.
- **`o.value` needs `o.Some?`.** Outside a place where `o.Some?` is known, Dafny rejects `o.value`
  ("destructor 'value' can only be applied …"). `match` binds the field to a name and avoids it.
- **The recursive call is the induction.** Inside `Find`, the call `Find(s[1..], x)` comes with
  `Find`'s `ensures` for `s[1..]`; the verifier does not look deeper than one level of the body.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a value or nothing, for any type | `datatype Opt<T> = None \| Some(val: T)` | R1 |
| build an answer | `Some(e)`, `None` | R1 |
| test which constructor | `o.Some?`, `o.None?` | R1 |
| read the field (only where `o.Some?` is known) | `o.val` | R1 |
| one case per constructor, naming the field | `match o case None => e1 case Some(v) => e2` | R2 |
| everything not matched above | a final `case _ => e` | R2 |
| `x` occurs / does not occur in `s` | `x in s`, `x !in s` | R3 |
| `x !in s` from head and tail | `s[0] != x` and `x !in s[1..]` | R3 |
| an index into the tail as an index into `s` | `s[1..][i] == s[i + 1]` | R3 |
| what a recursive call knows about its answer | the function's `ensures`, at the call's argument | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
