# E066 · Next value or own value: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `requires`/`ensures`, `if … else`, `==>` in an `ensures`,
and a class with fields read as `c.f` (E065). **New here:** the nullable class type `C?` ("a `C` or
`null`") next to the non-null type `C`, the value `null`, and the goal "target object might be
null" that every field read through a `C?` reference adds.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a statement, not an `assert`, shows the error it gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E066` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| target object might be null | a field read `x.f` (or a call `x.M()`) where `x` has a type `C?` and `x != null` is not known there | move the read inside `if x != null { … }`, or behind `x != null &&` / `x != null ==>` (R1, W1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on some path the value assigned to the result does not match that `ensures` | find the path (which branch of the `if`) and fix the value assigned there |
| out-parameter 'v', which is subject to definite-assignment rules, might be uninitialized at this return point | on some path the method never assigns `v` | assign `v` in every branch |
| Warning: the type of the other operand is a non-null type, so this comparison with 'null' will always return 'true' | you compared a reference of non-null type `C` with `null`; warnings are errors here | delete the test: a `C` is never null. Test only references of type `C?` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `NextVal`

Statement: a `Node` holds a number `val` and a reference `next` of type `Node?`: the following node,
or `null` when there is none. `NextVal(n)` returns the `val` of the node after `n` if there is one,
and `n`'s own `val` otherwise.

### Nullable references

**R1 · a nullable reference `c: C?`** changes the **goal list**. For a class `C`, the type `C?`
holds every `C` object and also `null`; the type `C` (no `?`) holds only objects. Every field read
`c.f` through a `C?` reference adds the goal `c != null`, and when it is not known Dafny reports
"target object might be null". Inside `if c != null { … }` the test is in the **context**, so the
read is allowed there. Through a reference of type `C` the read needs no test: its type already
says it is not null. Placeholders: `class Cell { var v: int  var link: Cell? }`, a parameter
`c: Cell?`, the result `r` (starting at `0`).

| Experiment | Verifier |
|---|---|
| probe `assert c != null;` | ✗ unknown |
| probe `r := c.v;` | ✗ target object might be null |
| off R1 `r := c.v;` | ✗ postcondition `ensures c != null ==> r == c.v` |

Before the `if`, `c` may be `null`, so the assert is unknown and the same read fails. Inside the
`if` the read is allowed; without it `r` stays `0`, which is wrong when `c` is an object.

### Worked combinations

**W1 · R1 on a field.** The number two links away from `x`, or `0` if a link is missing.
`x: Cell` is never null, so `x.v` needs no test; `x.link` and `x.link.link` have type `Cell?`, so
each is tested before a read goes through it, left to right in one guard
`x.link != null && x.link.link != null`. That works because `&&` evaluates its right side only
when the left side holds: the right side may read through `x.link`. The `ensures` lines use the
same rule with `&&` and `==>`.

| Experiment | Verifier |
|---|---|
| probe `r := x.v;` | ✓ known |
| probe `assert x.link != null;` | ✗ unknown |
| probe `if x.link.link != null && x.link != null { r := 1; }` | ✗ target object might be null |
| off W1 `r := x.link.link.v;` | ✗ postcondition `ensures x.link != null && x.link.link != null ==> r == x.link.link.v` |

The third probe has the two tests in the wrong order: `x.link.link` is read before `x.link` is known
to be non-null.

The exercise combines the two: `n` has type `Node`, so it is never null, and its field `n.next` has
type `Node?` (W1). Test `n.next` and read `n.next.val` only in the branch where the test holds (R1).

## Traps

- **`n` itself needs no test, and may not get one.** `n: Node` is non-null by its type. Writing
  `n != null` gives the warning "this comparison with 'null' will always return 'true'", and
  warnings are errors here (measured). Only `n.next`, of type `Node?`, is tested.
- **A read with no test fails even though one ensures guards it.** `v := n.next.val;` alone gives
  "target object might be null" (measured): the `==>` in the `ensures` protects the `ensures`, not
  the body.
- **The guard in the frozen `ensures` matters.** `ensures n.next != null ==> v == n.next.val` is
  well-formed because `==>` reads its right side only when the left holds. On a copy with
  `ensures v == n.next.val` alone, Dafny reports "target object might be null" in the `ensures`
  itself (measured).
- **Order inside `&&`.** Test the reference first, then read through it: `p != null && p.f > 0`, not
  `p.f > 0 && p != null` (W1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a reference that may be absent | type `C?` (a `C` or `null`), e.g. `var next: Node?` | R1 |
| a reference that is always there | type `C` (no `?`); never compare it with `null` | R1 |
| "no object" | `null` | R1 |
| read a field through a `C?` | inside `if p != null { … p.f … }` | R1 |
| test two links in one guard | `p != null && p.next != null` (left to right) | W1 |
| a spec about a field behind a `C?` | `ensures p != null ==> … p.f …` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
