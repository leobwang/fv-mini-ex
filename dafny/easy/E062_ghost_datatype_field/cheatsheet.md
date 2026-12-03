# E062 · Deposit with a ghost history: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `requires`/`ensures` and several out-parameters,
sequences (`|s|`, `s + [x]`, `s[..k]`), datatypes with named fields and the update `d.(f := e)`
(E031), and the split between ghost (specification-only) and compiled code (E046). **New here:** a
`ghost` field in a datatype constructor, writing it from compiled code, and a compiled field that
shadows it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E062` checks that.

Reading a ghost field in compiled code is a **resolution** error, reported before any verification,
and it stops Dafny from verifying anything in the file. So those lines are not probes: the entries
quote them, and the table below gives their messages.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end, what the verifier knows does not imply that `ensures` | the field the update left out, or the value the out-parameter is missing |
| a ghost field is allowed only in specification contexts | resolution error: compiled code (an assignment to a non-ghost variable, a return value, a compiled field's new value) reads a ghost field | read the compiled field that shadows it (R2) |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | resolution error: a compiled assignment sits under a test on a ghost field, e.g. `if \|s.log\| > 0 { n := 1; }` | branch on the compiled shadow instead |
| ghost variables such as len are allowed only in specification contexts. len was inferred to be ghost based on its declaration or initialization. | resolution error: `var len := \|s.log\|;` made `len` ghost, and compiled code then read `len` | the same: read the compiled shadow |
| == can only be applied to expressions of types that support equality (got Acct) | resolution error: compiled code compares two values of a datatype with a ghost field (`r := a == b;`) | compare the compiled fields; `==` on the whole value is fine in specifications |
| out-parameter 'n', which is subject to definite-assignment rules, might be uninitialized at this return point | some path never assigns `n` (the empty stub) | assign `n` |

---

## Part 1 · `Deposit`

Statement: `Acct(bal, count, deposits)` is an account with balance `bal`, a compiled count of the
deposits so far, and the ghost history `deposits` (every amount deposited, oldest first). Given
that `count == |deposits|`, return `b`: `a` with `x` added to the balance and appended to the
history, still with `count == |deposits|`, and `n`, the number of deposits after this one.

### Writing a ghost field

**R1 · `datatype D = D(f: T, ghost g: U)`** declares a constructor field that exists only for the
verifier: the compiler erases it. Specifications (`ensures`, `assert`, `ghost var`) read `d.g` like
any field. Compiled code may still **write** it, in a constructor call `D(e1, e2)` or an update
`d.(g := e)`: the new value `e` of a ghost field is a specification expression, so it may read
ghost fields itself. An update that leaves `g` out keeps its old value, and every `ensures` about
`g` stays on the **goal list**. Placeholders: `datatype Score = Score(total: int, count: nat, ghost
log: seq<int>)`, `s: Score`, `x: int`; `r` starts as `s.(total := s.total + x)`.

| Experiment | Verifier |
|---|---|
| probe `assert r.log == s.log;` | ✓ known |
| probe `ghost var len := \|r.log\|;` | ✓ known |
| off R1 `r := r.(log := r.log + [x]);` | ✗ postcondition `ensures r.log == s.log + [x]` |
| probe `assert r.log == s.log + [x];` | ✓ known |

The first probe shows that updating `total` kept `log`. A `ghost var` may read the ghost field.
So may a plain `var len := |r.log|;`: Dafny then infers that `len` is ghost, and the error comes
only when compiled code reads `len` ("ghost variables such as len are allowed only in
specification contexts").

### Using the value at run time

**R2 · a compiled shadow** of a ghost field. Compiled code may not read a ghost field: `n :=
|s.log|;` and `if |s.log| > 0 { … }` around a compiled assignment are resolution errors. To have the
value at run time, keep a compiled field (`count`) that tracks it, tie the two with a `requires`
(added to the **context**) and an `ensures` (on the **goal list**), here `s.count == |s.log|`, and
read the compiled field. Placeholders: `s: Score`, `requires s.count == |s.log|`, the result `n`,
which starts as `0`.

| Experiment | Verifier |
|---|---|
| probe `assert n == \|s.log\|;` | ✗ unknown |
| off R2 `n := s.count;` | ✗ postcondition `ensures n == \|s.log\|` |

### Worked combinations

**W1 · R1 + R2:** drop the last log entry. One update changes the compiled count and the ghost log
together (R1), so the shadow `count == |log|` holds again for the next caller (R2). The `requires`
gives `count > 0`, so `s.count - 1` is a `nat` and the log is nonempty. `total` stays as it is:
subtracting the last amount would read `s.log` in compiled code, a resolution error, so it would
need a compiled copy of that amount.

| Experiment | Verifier |
|---|---|
| probe `assert s.log != [];` | ✓ known |
| off W1 `r := s.(count := s.count - 1, log := s.log[..\|s.log\| - 1]);` | ✗ postcondition `ensures r.log == s.log[..\|s.log\| - 1]` |

The exercise combines them: one update of all three fields of `a` (R1, as in W1), and `n` read
from the compiled count, never from the ghost history (R2).

## Traps

- **Writing a ghost field is allowed; reading it into compiled code is not.** In `a.(deposits :=
  a.deposits + [x])` the right-hand side reads `a.deposits`, and that is fine: the new value of a
  ghost field is a specification expression. `n := |b.deposits|;` is the resolution error "a ghost
  field is allowed only in specification contexts", and a resolution error stops all verification
  of the file.
- **A field left out of an update keeps its old value.** Forgetting `deposits := …` or `count := …`
  gives a postcondition error on the `ensures` about that field.
- **Only the first failing `ensures` may be reported.** Without `count := …`, both `ensures b.count
  == |b.deposits|` and `ensures n == |b.deposits|` are false, but only the first is reported: after
  it the verifier assumes it, and `n == b.count` then gives the second.
- **No compiled `==` on the datatype.** A datatype with a ghost field does not support equality in
  compiled code (`r := a == b;` is a resolution error), because the compiled values cannot see the
  ghost part. In specifications, `ensures b == a.(…)` is fine.
- **The checker forces the shadow, not the update syntax.** `b := Acct(a.bal + x, a.count + 1,
  a.deposits + [x]);` (a constructor call with a ghost argument) verifies as well, and so does
  `n := a.count + 1;`. Any route that never reads `deposits` in compiled code is the lesson.
- **The empty stub** gives a postcondition error on each of the four `ensures` and "out-parameter
  'n' … might be uninitialized".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a field only the verifier sees | `datatype D = D(f: T, ghost g: U)` | R1 |
| read it | in `ensures`/`requires`/`assert`/`invariant`, or `ghost var v := d.g;` | R1 |
| write it from compiled code | `d.(g := e)` or `D(e1, e2)`; `e` may read ghost fields | R1 |
| use its value at run time | a compiled field `c` with `requires`/`ensures d.c == F(d.g)`, then read `d.c` | R2 |
| change compiled and ghost fields together | one update `d.(c := …, g := …)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
