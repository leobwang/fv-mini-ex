# E034 · Sum after push: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, `Seq<int>`. **New here:** `s.drop_last()` and `s.last()` in a recursive spec fn, and
how far Verus unfolds it by itself; sequence extensionality (`=~=`) for an equality that sits inside
a function's argument.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E034` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the verifier knows at the end does not imply that clause | the `assert` that supplies the missing fact: a sequence equality (R2) or a deeper unfolding (R1) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |
| `note: diagnostics via expansion` followed by the clause alone | the clause is one equation between spec fn values, so there is no ✔/✘ tree to split it | look for the fact about the arguments that is missing |

In the expansion Verus writes the parameters as `old(s)`, `old(x)`: the values passed in.

---

## Part 1 · `sum_push`

Statement: `sum(s.push(x)) == sum(s) + x` for every `s: Seq<int>` and `x: int`, where `sum(s)` is
the sum of the elements of `s`, defined from the last element: `sum` of the empty sequence is `0`,
and otherwise `sum(s) == sum(s.drop_last()) + s.last()`. `s.push(x)` is `s` with `x` appended,
`s.drop_last()` is `s` without its last element, and `s.last()` is that last element.

### Unfolding a last-element spec fn

**R1 · `s.drop_last()` and `s.last()`** change the **context** through the definition of the spec
fn that uses them: every `count(t)` that appears in a goal or an `assert` is unfolded **one** level,
to `count(t.drop_last())` plus the contribution of `t.last()`, once the verifier knows
`t.len() > 0`. A term that only appears after that unfolding (`count(s.drop_last())` below) is not
unfolded again until a line names it. Facts about `drop_last` and `last` themselves (the length,
each entry) are known automatically. In the exercise one level is all you need, and Verus does it by
itself. Placeholders: `count(s)` = how many elements of `s` are positive, `s: Seq<int>` with
`s.len() >= 2` and its last two elements positive.

| Experiment | Verifier |
|---|---|
| probe `assert(count(s) == count(s.drop_last()) + 1);` | ✓ known |
| probe `assert(s.drop_last().last() == s[s.len() - 2]);` | ✓ known |
| off R1 `assert(count(s.drop_last()) == count(s.drop_last().drop_last()) + 1);` | ✗ postcondition `count(s) == count(s.drop_last().drop_last()) + 2,` |

### Equal arguments

**R2 · `assert(a =~= b);`** changes the **context**: it makes the verifier compare the two sequences
element by element (extensionality), and afterwards `a == b` is known. A `==` between sequences at
the top of an `assert` or `ensures` is compared that way by itself, but an equality hidden
**inside** a function argument is not: to get `count(a) == count(b)` the verifier needs `a == b` as
a known fact first. Placeholders: `s: Seq<int>`, `0 <= i < s.len()`; `s.update(i, s[i])` is `s`
with entry `i` overwritten by its own value, so it is `s` again.

| Experiment | Verifier |
|---|---|
| probe `assert(count(s.update(i, s[i])) == count(s));` | ✗ unknown |
| probe `assert(s.update(i, s[i]) == s);` | ✓ known |
| off R2 `assert(s.update(i, s[i]) =~= s);` | ✗ postcondition `count(s.update(i, s[i])) == count(s),` |

The second probe passes, and with it in place the postcondition does too: a top-level `==` does the
element-by-element comparison, and its result is then a known fact. `=~=` states the intent: it
always asks for that comparison.

### Worked combinations

**W1 · R1 + R2:** overwrite the last element of `s` with `v`. `count(s.update(s.len() - 1, v))`
unfolds one level by itself (R1), to `count` of that sequence without its last element plus `v`'s
contribution. That shorter sequence is `s.drop_last()` element by element, and R2 makes it known.

| Experiment | Verifier |
|---|---|
| probe `assert(s.update(s.len() - 1, v).last() == v);` | ✓ known |
| off W1 `assert(s.update(s.len() - 1, v).drop_last() =~= s.drop_last());` | ✗ postcondition `count(s.update(s.len() - 1, v)) == count(s.drop_last()) + if v > 0 { 1nat } else { 0nat },` |

The exercise has the same shape with `push` in place of `update`: one automatic unfolding, then one
sequence equality.

## Traps

- **Verus proves a top-level sequence equality element by element by itself, but it will not
  rewrite `f(a)` into `f(b)` until `a == b` is a known fact** (R2). Assert the equality of the
  arguments, not of the function values: `assert(sum(s.push(x).drop_last()) == sum(s));` fails.
- **One level of unfolding is automatic, the second is not** (R1). Here one level is enough; the
  missing fact is about the argument, not about `sum`.
- **`s.last()` and `s.drop_last()` assume `s.len() > 0`.** The definition only uses them in that
  branch, and `s.push(x)` always has length `s.len() + 1 > 0`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold `f(t)` one level (`f` peels the last element) | nothing: automatic for every `f(t)` in a goal or `assert` | R1 |
| unfold the next level, `f(t.drop_last())` | `assert(f(t.drop_last()) == …);` naming that term | R1 |
| `f(a) == f(b)` for equal sequences `a`, `b` | `assert(a =~= b);` first | R2 |
| a sequence equality on its own | `assert(a =~= b);` (a top-level `assert(a == b);` also works) | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
